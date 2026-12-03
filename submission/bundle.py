"""Build a standalone Lean file from this project's local imports and optionally check it."""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
IDENT = r"(?:[^\W\d][\w'!?]*|«[^»\n]+»)"
NAME = rf"{IDENT}(?:\.{IDENT})*"
IMPORT = re.compile(r"^\s*import\s+(.+?)\s*$")
NAMESPACE = re.compile(rf"^namespace\s+({NAME})\s*$")
SECTION = re.compile(r"^(?:noncomputable\s+)?section(?:\s+\S+)?\s*$")
END = re.compile(r"^end(?:\s+\S+)?\s*$")
PRIVATE = re.compile(rf"\bprivate\s+(?:noncomputable\s+|unsafe\s+|partial\s+)*"
                     rf"(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\s+({NAME})")
DECL = re.compile(rf"^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local)\s+)*"
                  rf"(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\s+({NAME})")


def masked(source):
    """Mask comments and strings, preserving offsets and newlines, including nested comments."""
    chars = list(source)
    i, depth, string = 0, 0, False
    while i < len(source):
        if not depth and not string and source.startswith("--", i):
            j = source.find("\n", i)
            j = len(source) if j < 0 else j
            chars[i:j] = " " * (j-i)
            i = j
        elif not string and source.startswith("/-", i):
            depth += 1
            chars[i:i+2] = "  "
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            chars[i:i+2] = "  "
            i += 2
        elif not depth and source[i] == '"':
            string = not string
            chars[i] = " "
            i += 1
        elif string and source[i] == "\\" and i+1 < len(source):
            chars[i:i+2] = [" ", "\n" if source[i+1] == "\n" else " "]
            i += 2
        else:
            if (depth or string) and chars[i] != "\n":
                chars[i] = " "
            i += 1
    if depth or string:
        raise ValueError("unterminated comment or quoted string")
    return "".join(chars)


@dataclass
class Module:
    name: str
    data: bytes
    lines: list
    code: list
    imports: list
    import_lines: set


def local_path(name):
    return ROOT.joinpath(*[p.removeprefix("«").removesuffix("»") for p in name.split(".")]).with_suffix(".lean")


def read_module(name):
    if not re.fullmatch(NAME, name):
        raise ValueError(f"invalid Lean module name: {name}")
    data = local_path(name).read_bytes()
    source = data.decode("utf-8-sig").replace("\r\n", "\n")
    lines, code = source.splitlines(), masked(source).splitlines()
    imports, headers = [], set()
    in_header = True
    for i, line in enumerate(code):
        if not line.strip():
            continue
        if match := IMPORT.fullmatch(line):
            if not in_header:
                raise ValueError(f"unexpected late import in {name}:{i+1}")
            names = match[1].split()
            if not all(re.fullmatch(NAME, module) for module in names):
                raise ValueError(f"unsupported import syntax in {name}:{i+1}")
            imports.extend(names)
            headers.add(i)
        else:
            if in_header and re.match(r"^\s*(?:module|prelude|public\s+import|meta\s+import)\b", line):
                raise ValueError(f"module-system header needs explicit handling in {name}:{i+1}")
            in_header = False
    return Module(name, data, lines, code, imports, headers)


def dependency_order(targets):
    done, visiting, ordered, imports = set(), [], [], []

    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError("cyclic local imports: " + " -> ".join(visiting+[name]))
        visiting.append(name)
        module = read_module(name)
        for dep in module.imports:
            if local_path(dep).is_file():
                visit(dep)
            elif dep not in imports:
                upstream = {"Mathlib", "Lean", "Init", "Lake", "Std", "Aesop", "Batteries", "Qq",
                            "Cli", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
                if dep.split(".", 1)[0] not in upstream:
                    raise ValueError(f"{name} imports missing project module {dep}")
                imports.append(dep)
        visiting.pop()
        done.add(name)
        ordered.append(module)

    for name in targets:
        visit(name)
    return ordered, imports


def scope_info(module):
    stack, scopes, private, declarations = [], [], set(), set()
    for i, line in enumerate(module.code):
        if match := NAMESPACE.fullmatch(line):
            stack.append(match[1])
        elif SECTION.fullmatch(line):
            stack.append("")
        elif END.fullmatch(line):
            if not stack:
                raise ValueError(f"unbalanced end in {module.name}:{i+1}")
            stack.pop()
        scope = ".".join(s for s in stack if s)
        scopes.append(scope)
        if match := PRIVATE.search(line):
            short = match[1]
            if "." in short:
                raise ValueError(f"explicitly qualified private declaration in {module.name}:{i+1}")
            private.add((scope, short))
        if match := DECL.match(line):
            declarations.add((scope, match[1]))
    return scopes, private, len(stack), declarations


def module_body(module, info, collisions):
    """Keep the original namespace for field notation and freshen colliding private siblings."""
    scopes, private, unclosed, _ = info
    suffix = "_packed_" + re.sub(r"\W", "_", module.name) + "_" + digest(module.name.encode())[:8]
    renames = {key: key[1]+suffix for key in (private & collisions)}
    full_names = {".".join(filter(None, key)): new for key, new in renames.items()}
    tokens = re.compile(rf"(?<![\w'.])({NAME})(?![\w'])")
    # In source files Lean implicitly closes outstanding sections at EOF.
    # Closing them explicitly prevents them from consuming the next file.
    out = [f"-- Project module {module.name}", "section"]
    for i, (line, code) in enumerate(zip(module.lines, module.code)):
        if i in module.import_lines:
            continue
        edits = []
        for match in tokens.finditer(code) if renames else ():
            token = match[1]
            name = token.removeprefix("_root_.")
            short = name.rsplit(".", 1)[-1]
            new = full_names.get(name)
            if not new and not token.startswith("_root_."):
                # Resolve nearest enclosing private name, including receiver.field.
                active = [(len(scope), candidate) for (scope, old), candidate in renames.items()
                          if old == short and (not scope or scopes[i] == scope or scopes[i].startswith(scope+"."))]
                if active:
                    new = max(active)[1]
            if new:
                edits.append((match.end()-len(short), match.end(), new))
        for start, end, replacement in sorted(edits, reverse=True):
            line = line[:start] + replacement + line[end:]
        out.append(line)
    out.extend("end" for _ in range(unclosed))
    out.extend(["end", ""])
    return "\n".join(out)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build(targets, audits):
    ordered, imports = dependency_order(targets)
    chunks = ["-- Standalone Lean proof; generated by submission/bundle.py.",
              "\n".join(f"import {name}" for name in imports), ""]
    info = {m.name: scope_info(m) for m in ordered}
    counts = Counter(key for _, _, _, keys in info.values() for key in keys)
    collisions = {key for key, count in counts.items() if count > 1}
    chunks.extend(module_body(m, info[m.name], collisions) for m in ordered)
    for name in audits:
        if not re.fullmatch(NAME, name):
            raise ValueError(f"invalid theorem name: {name}")
        chunks.append(f"#print axioms {name}")
    data = ("\n".join(chunks)+"\n").encode("utf-8")
    return data, ordered, imports


def capture(args, **kwargs):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace", **kwargs)
    if result.returncode:
        raise RuntimeError(f"exit {result.returncode}: {' '.join(map(str, args))}\n{result.stdout}")
    return result.stdout.strip()


def git_rev(path):
    return capture(["git", "-C", str(path), "rev-parse", "HEAD"])


def package_libraries(mathlib, manifest):
    libraries = {"mathlib": mathlib / ".lake/build/lib/lean"}
    for pkg in manifest["packages"]:
        candidates = (mathlib / ".lake/packages" / pkg["name"], mathlib.parent / pkg["name"])
        directory = next((p for p in candidates if (p/".git").exists()), None)
        if directory is None or git_rev(directory) != pkg["rev"]:
            raise ValueError(f"the cached {pkg['name']} checkout must match revision {pkg['rev']}")
        libraries[pkg["name"]] = directory / ".lake/build/lib/lean"
    return {name: path.resolve() for name, path in libraries.items() if path.is_dir()}


def verify(data, ordered, imports, targets, audits, mathlib, lean):
    pin = next(p["rev"] for p in json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
               if p["name"] == "mathlib")
    if git_rev(mathlib) != pin:
        raise ValueError(f"expected mathlib revision {pin}")
    manifest = json.loads((mathlib/"lake-manifest.json").read_text())
    libraries = package_libraries(mathlib, manifest)
    toolchain = (ROOT/"lean-toolchain").read_text().strip()
    with tempfile.TemporaryDirectory(prefix="chenlin-standalone-") as tmp:
        checkout = Path(tmp)/"mathlib"
        capture(["git", "clone", "--quiet", "--shared", "--no-checkout", str(mathlib), str(checkout)])
        capture(["git", "-C", str(checkout), "checkout", "--quiet", "--detach", pin])
        if (checkout/"lean-toolchain").read_text().strip() != toolchain:
            raise ValueError("the repository and mathlib pin different Lean toolchains")
        if (checkout/".lake").exists():
            raise ValueError("the fresh source checkout already has a local build directory")
        # Only prebuilt mathlib and its manifest-listed dependencies are visible.
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries.values())))
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_SYSROOT", None)
        env["ELAN_TOOLCHAIN"] = toolchain
        def run(*args):
            return capture([lean, *args], cwd=checkout, env=env)
        version = run("--version")
        expected = toolchain.split(":v")[-1]
        if f"version {expected}," not in version:
            raise ValueError(f"unexpected Lean executable: {version}")
        stdlib = Path(run("--print-libdir")).resolve()
        roots = {"lean-stdlib": stdlib, **libraries}
        for module in ordered:
            rel = module.name.replace(".", "/")+".olean"
            if any((lib/rel).exists() for lib in roots.values()):
                raise ValueError(f"project module {module.name} present in clean verification path")
        source = checkout/"PackedChenLin.lean"
        source.write_bytes(data)
        dependency_paths = [Path(s).resolve() for s in run("--deps", source.name).splitlines() if s]
        direct = []
        for path in dependency_paths:
            owner = next(((name, lib) for name, lib in roots.items() if path.is_relative_to(lib)), None)
            if owner is None:
                raise ValueError(f"non-upstream dependency {path}")
            direct.append({"package": owner[0], "olean": path.relative_to(owner[1]).as_posix()})
        output = run(source.name)
        if any(word in output for word in ("sorryAx", "Lean.ofReduceBool", "declaration uses 'sorry'")):
            raise ValueError("the Lean audit reported a placeholder or a native evaluation axiom")
        reports = {}
        for entry in re.finditer(r"(?m)^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", output):
            reports[entry[1]] = [a.strip() for a in entry[2].split(",") if a.strip()]
        for entry in re.finditer(r"(?m)^'([^'\n]+)' does not depend on any axioms", output):
            reports[entry[1]] = []
        for name in audits:
            if name not in reports:
                raise ValueError(f"missing axiom report for {name}")
        permitted_axioms = {"propext", "Classical.choice", "Quot.sound"}
        for name, ax in reports.items():
            unexpected = sorted(set(ax) - permitted_axioms)
            if unexpected:
                raise ValueError(f"unexpected axioms for {name}: {', '.join(unexpected)}")
        return {
            "verification": "local standalone Lean kernel check", "lean_exit_code": 0,
            "lean_version": version, "mathlib_commit": pin, "lean_toolchain": toolchain,
            "source_sha256": digest(data), "source_bytes": len(data),
            "targets": targets, "final_axiom_queries": audits, "external_imports": imports,
            "resolved_direct_dependency_count": len(dependency_paths),
            "resolved_direct_dependencies": direct,
            "upstream_dependency_revisions": {p["name"]: p["rev"] for p in manifest["packages"]},
            "project_oleans_on_search_path": 0, "axioms_by_declaration": reports,
            "modules_in_dependency_order": [{"name": m.name, "source_sha256": digest(m.data)} for m in ordered],
            "lean_output": output.splitlines(),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", help="one or more local Lean module names")
    parser.add_argument("--all", action="store_true", help="include every root-level project Lean module")
    parser.add_argument("--audit", action="append", default=[], metavar="THEOREM",
                        help="append a fully qualified #print axioms query; repeat as needed")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, help="verify in a fresh clone using this pinned mathlib cache")
    parser.add_argument("--lean", default="lean", help="Lean executable or elan shim")
    parser.add_argument("--receipt", type=Path, help="write the successful verification report as JSON")
    parser.add_argument("--expect-sha256", help="require this exact SHA-256 digest of the generated source")
    args = parser.parse_args()
    targets = list(dict.fromkeys(args.targets +
                       (sorted(p.stem for p in ROOT.glob("*.lean")) if args.all else [])))
    if not targets or (args.receipt and not args.mathlib):
        parser.error("provide target modules or --all; --receipt requires --mathlib")
    data, ordered, imports = build(targets, args.audit)
    if args.output.resolve().parent == ROOT and args.output.suffix == ".lean":
        parser.error("choose an output outside the root module directory")
    sha = digest(data)
    if args.expect_sha256 and sha != args.expect_sha256.lower():
        raise ValueError(f"generated SHA-256 {sha} differs from the requested digest")
    print(f"{len(ordered)} project modules; {len(data)} bytes; SHA-256 {sha}", flush=True)
    report = None
    if args.mathlib:
        report = verify(data, ordered, imports, targets, args.audit, args.mathlib.resolve(), args.lean)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data)
    if report:
        if args.receipt:
            args.receipt.parent.mkdir(parents=True, exist_ok=True)
            args.receipt.write_bytes((json.dumps(report, ensure_ascii=False, indent=2)+"\n").encode())
        print("\n".join(report["lean_output"][-3:]))


if __name__ == "__main__":
    main()
