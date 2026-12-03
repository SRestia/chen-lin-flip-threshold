import FrozenBoxBase

/-! Scalar coefficient tests for the five frozen-center boxes. -/
namespace ChenLin.FrozenBox
def terms (n : ℕ) := if 6 ≤ n then (n-6)/2+1 else 0
def unitB (n : ℕ) := B.pt (if n=0 then 1 else 0)
def opA (b : Box) (a : ℕ → B) (n : ℕ) :=
  (((unitB n).add (lagB 1 a n)).sub ((B.pt (b.q0+b.nu)).mul (lagB 2 a n))).add
    ((B.pt b.nu).mul (lagB 3 a n))
def opC (b : Box) (a : B) (c : ℕ → B) (n : ℕ) := a.sub ((B.pt b.nu).mul (lagB 2 c n))
def opP (b : Box) (a : ℕ → B) (n : ℕ) := (a n).add ((B.pt b.nu).mul (lagB 2 a n))
def opD (b : Box) (p : B) (ac cc : ℕ → B) (n : ℕ) :=
  let z := (p.sub (b.dq.mul (lagB 2 ac n))).add (b.e.mul (lagB 4 cc n))
  (z.sub (sumB (fun i => signedB i ((b.j i).mul (cc (n-6-2*i)))) (terms n))).clip
def convB (f g : ℕ → B) (n : ℕ) := sumB (fun i => (f i).mul (g (n-i))) (n+1)
def convR (f g : ℕ → ℝ) (n : ℕ) := sumR (fun i => f i*g (n-i)) (n+1)
def rate : ℚ := 399/500
def rowCheck (b : Box) (t : Table) (n : ℕ) : Bool :=
  let v := val t
  let a := fun i => (v i).a
  let c := fun i => (v i).c
  let d := fun i => (v i).d
  (a n).covers (opA b a n) &&
    (c n).covers (opC b (a n) c n) &&
    (d n).covers (opD b (opP b a n) (fun i => (v i).ac) (fun i => (v i).cc) n) &&
    (v n).ac.covers (convB a d n) &&
    (v n).cc.covers (convB c d n) &&
    decide (n=0 ∨ (d n).hi ≤ rate^(n-1))
def check (b : Box) (t : Table) (N : ℕ) : Bool :=
  (List.range N).all (rowCheck b t) && decide (2*(val t (N-1)).d.hi ≤ rate^N)

end ChenLin.FrozenBox
