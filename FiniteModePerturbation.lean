import FiniteHostRealization
import FlipWindowCoefficient

/-! From a rotation plane of a finite skew kernel to ordinary tournament witnesses. -/

namespace ChenLin.FiniteMode

open scoped BigOperators Topology
open ChenLin.FiniteHost ChenLin.FlipWindow Polynomial Filter

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def avg (f : V → ℝ) : ℝ := (∑ i, f i) / Fintype.card V

@[simp] theorem avg_const (a : ℝ) : avg (fun _ : V => a) = a := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg]

omit [Nonempty V] in
@[simp] theorem avg_add (f g : V → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

omit [Nonempty V] in
@[simp] theorem avg_scale (c : ℝ) (f : V → ℝ) :
    avg (fun i => c * f i) = c * avg f := by simp [avg, ← Finset.mul_sum, mul_div_assoc]

/-- All identities refer to the normalized counting measure on the types. -/
structure Rotation (V : Type*) [Fintype V] (ω : ℝ) where
  base : V → V → ℝ
  h : V → ℝ
  g : V → ℝ
  skew : ∀ i j, base j i = -base i j
  row : ∀ i, avg (base i) = 0
  rot_h : ∀ i, avg (fun j => base i j * h j) = ω * g i
  rot_g : ∀ i, avg (fun j => base i j * g j) = -ω * h i
  mean_h : avg h = 0
  mean_g : avg g = 0
  moment_hh : avg (fun i => h i * h i) = 1
  moment_hg : avg (fun i => h i * g i) = 0

def sign (b : Bool) : ℝ := if b then 1 else -1

namespace Rotation

variable {ω : ℝ} (D : Rotation V ω)

def prob (ε : ℝ) (i j : V) : ℝ := (1 + D.base i j + ε * (D.h i - D.h j)) / 2

omit [Nonempty V] in
theorem step_eq (b : Bool) (ε : ℝ) (i j : V) :
    2 * step (D.prob ε) b i j = 1 + sign b * (D.base i j + ε*(D.h i-D.h j)) := by
  cases b <;> simp [prob, step, sign, D.skew j i] <;> ring

/-- The normalized transfer sends the three distinguished coordinates to
exactly the three polynomial coefficients used in the window calculation. -/
private theorem transfer (b : Bool) (ε c x y : ℝ) (i : V) :
    avg (fun j => 2 * step (D.prob ε) b i j * (c+x*D.h j+y*D.g j)) =
      (c - sign b * ε * x) + sign b*(ε*c-ω*y)*D.h i + sign b*ω*x*D.g i := by
  let s := sign b
  have hex (j : V) : 2 * step (D.prob ε) b i j * (c+x*D.h j+y*D.g j) =
      (c + s*ε*c*D.h i) +
      (x + s*ε*x*D.h i - s*ε*c) * D.h j +
      (y + s*ε*y*D.h i) * D.g j +
      (s*c)*D.base i j + (s*x)*(D.base i j * D.h j) + (s*y)*(D.base i j * D.g j) +
      (-s*ε*x)*(D.h j * D.h j) + (-s*ε*y)*(D.h j * D.g j) := by
    rw [step_eq]
    dsimp [s]; ring
  simp_rw [hex]
  simp only [avg_add, avg_const, avg_scale, D.mean_h, D.mean_g, D.row, D.rot_h, D.rot_g,
    D.moment_hh, D.moment_hg, mul_zero, add_zero, mul_one, s]
  ring

private theorem rooted_eval (w : List Bool) (ε : ℝ) (i : V) :
    let p := polynomialRun ω (w.map sign)
    2^w.length * rooted (D.prob ε) w i =
      p.1.eval ε + p.2.1.eval ε * D.h i + p.2.2.eval ε * D.g i := by
  induction w generalizing i with
  | nil => simp [rooted, polynomialRun]
  | cons b w ih =>
    let p := polynomialRun ω (w.map sign)
    have hex (j : V) :
        2^(w.length+1) * (step (D.prob ε) b i j * rooted (D.prob ε) w j) =
        2 * step (D.prob ε) b i j *
          (p.1.eval ε + p.2.1.eval ε * D.h j + p.2.2.eval ε * D.g j) := by
      rw [← ih j, pow_succ]; ring
    have hh := D.transfer b ε (p.1.eval ε) (p.2.1.eval ε) (p.2.2.eval ε) i
    simp only [List.length_cons, rooted, List.map_cons, polynomialRun, eval_sub, eval_mul,
      eval_C, eval_X]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [hex]
    change avg _ = _
    rw [hh]
    dsimp [p]; ring

theorem normalized_density_eval (w : List Bool) (ε : ℝ) :
    2^w.length * density (D.prob ε) w = (polynomialRun ω (w.map sign)).1.eval ε := by
  unfold density
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [D.rooted_eval w ε]
  change avg _ = _
  simp [D.mean_h, D.mean_g]

/-- Any finite rotation plane with strictly interior arc probabilities converts
a positive window coefficient into a finite loopless tournament counterexample. -/
theorem strict_witness_of_eventually [LinearOrder V] (hinterior : ∀ i j, |D.base i j| < 1)
    (w : List Bool) (hw : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 →
      1 < (polynomialRun ω (w.map sign)).1.eval ε) :
    ∃ (m : ℕ) (R : (V × Fiber m) → (V × Fiber m) → Prop),
      (∀ x, ¬ R x x) ∧ (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      (1/2 : ℝ)^w.length <
        (Nat.card {p : Fin (w.length+1) → V × Fiber m // ArcPreserving R w p} : ℝ) /
        (Fintype.card (V × Fiber m) : ℝ)^(w.length+1) := by
  have good (i j : V) : ∀ᶠ ε in 𝓝 (0 : ℝ), D.prob ε i j ∈ Set.Icc 0 1 := by
    have h := abs_lt.mp (hinterior i j)
    have hzero : D.prob 0 i j ∈ Set.Ioo 0 1 := by
      simp only [prob, zero_mul, add_zero, Set.mem_Ioo]
      constructor <;> linarith
    have hc : ContinuousAt (fun ε => D.prob ε i j) 0 := by unfold prob; fun_prop
    exact (hc.eventually (isOpen_Ioo.mem_nhds hzero)).mono (fun _ hε => ⟨hε.1.le, hε.2.le⟩)
  have hg : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j : V, D.prob ε i j ∈ Set.Icc 0 1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (good i)
  have both := hg.and hw
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp both
  let ε := r/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have ht := hall (y := ε) (by dsimp [ε]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
  have hh := ht.2 he.ne'
  rw [← D.normalized_density_eval] at hh
  have hgap : (1/2 : ℝ)^w.length < density (D.prob ε) w := by
    rw [div_pow, one_pow]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hcomp (i j : V) : D.prob ε i j + D.prob ε j i = 1 := by
    simp only [prob, D.skew i j]; ring
  obtain ⟨m, h⟩ := strict_finite_witness ht.1 hcomp w hgap
  exact ⟨m, arc m (cutoff (D.prob ε) m), h⟩

theorem strict_witness [LinearOrder V] (hinterior : ∀ i j, |D.base i j| < 1)
    (w : List Bool) (hw : 0 < windowSum ω (w.map sign)) :
    ∃ (m : ℕ) (R : (V × Fiber m) → (V × Fiber m) → Prop),
      (∀ x, ¬ R x x) ∧ (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      (1/2 : ℝ)^w.length <
        (Nat.card {p : Fin (w.length+1) → V × Fiber m // ArcPreserving R w p} : ℝ) /
        (Fintype.card (V × Fiber m) : ℝ)^(w.length+1) :=
  D.strict_witness_of_eventually hinterior w (positive_window_strict_perturbation ω (w.map sign) hw)

#print axioms normalized_density_eval
#print axioms strict_witness

end Rotation
end
end ChenLin.FiniteMode



