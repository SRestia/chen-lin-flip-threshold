import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-! The second coefficient of a finite Chen–Lin flip word.

The chronological order is from the right end to the left end. All contiguous
intervals are counted in the ordinary order of the list.
-/

namespace ChenLin.FlipWindow

noncomputable section

open scoped BigOperators Topology
open Polynomial

/-- The exact constant and two first-Fourier coordinates, as polynomials
in the perturbation parameter X. -/
def polynomialRun (ω : ℝ) : List ℝ → ℝ[X] × ℝ[X] × ℝ[X]
  | [] => (1, 0, 0)
  | s :: w =>
      let v := polynomialRun ω w
      (v.1 - C s * (X * v.2.1), C s * (X * v.1 - C ω * v.2.2), C (s*ω) * v.2.1)

/-- Second coefficient of the constant mode, and first coefficients of the
two Fourier coordinates. -/
def run (ω : ℝ) : List ℝ → ℝ × ℝ × ℝ
  | [] => (0, 0, 0)
  | s :: w =>
      let v := run ω w
      (v.1 - s * v.2.1, s * (1 - ω * v.2.2), s * ω * v.2.1)

theorem polynomial_coefficients (ω : ℝ) (w : List ℝ) :
    (polynomialRun ω w).1.coeff 0 = 1 ∧
    (polynomialRun ω w).2.1.coeff 0 = 0 ∧ (polynomialRun ω w).2.2.coeff 0 = 0 ∧
    (polynomialRun ω w).1.coeff 2 = (run ω w).1 ∧
    (polynomialRun ω w).2.1.coeff 1 = (run ω w).2.1 ∧
    (polynomialRun ω w).2.2.coeff 1 = (run ω w).2.2 := by
  induction w with
  | nil => simp [polynomialRun, run, coeff_one]
  | cons s w ih =>
    obtain ⟨hc, hx, hy, hcc, hxx, hyy⟩ := ih
    simp [polynomialRun, run, coeff_X_mul, hc, hx, hy, hcc, hxx, hyy, mul_assoc]

/-- Sum over nonempty prefixes with a weight indexed by length minus one. -/
def prefixes (w : List ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range w.length, (w.take (j + 1)).prod * f j

theorem prefixes_cons (s : ℝ) (w : List ℝ) (f : ℕ → ℝ) :
    prefixes (s :: w) f = s * (f 0 + prefixes w (fun j => f (j+1))) := by
  simp only [prefixes, List.length_cons, Finset.sum_range_succ', List.take_succ_cons,
    List.prod_cons, List.take_zero, List.prod_nil, mul_one]
  rw [mul_add, Finset.mul_sum]
  have h : (∑ j ∈ Finset.range w.length, s * (w.take (j+1)).prod * f (j+1)) =
      ∑ j ∈ Finset.range w.length, s * ((w.take (j+1)).prod * f (j+1)) := by
    simp only [mul_assoc]
  linarith

theorem prefixes_scale (s : ℝ) (w : List ℝ) (f : ℕ → ℝ) :
    prefixes w (fun j => s * f j) = s * prefixes w f := by
  simp only [prefixes, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Oscillation of the injected Fourier mode after successive rotations. -/
def wave (ω : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 => (-ω * (wave ω n).2, ω * (wave ω n).1)

theorem modes_as_prefixes (ω : ℝ) (w : List ℝ) :
    (run ω w).2.1 = prefixes w (fun j => (wave ω j).1) ∧
    (run ω w).2.2 = prefixes w (fun j => (wave ω j).2) := by
  induction w with
  | nil => simp [run, prefixes]
  | cons s w ih =>
    simp only [run, prefixes_cons, wave]
    rw [prefixes_scale, prefixes_scale, ← ih.1, ← ih.2]
    constructor <;> ring

/-- An interval of length j+1 has this signed coefficient. -/
def windowWeight (ω : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => -(wave ω j).1

theorem wave_parity (ω : ℝ) (k : ℕ) :
    wave ω (2*k) = ((-(ω^2))^k, 0) ∧
    wave ω (2*k+1) = (0, ω * (-(ω^2))^k) := by
  induction k with
  | zero => simp [wave]
  | succ k ih =>
    have he : wave ω (2*k+1+1) = ((-(ω^2))^(k+1), 0) := by
      rw [wave, ih.2]
      apply Prod.ext
      · dsimp
        rw [pow_succ]
        ring
      · simp
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact ⟨he, by rw [wave, he]; simp⟩

theorem windowWeight_odd_length (ω : ℝ) (k : ℕ) :
    windowWeight ω (2*k) = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, windowWeight, (wave_parity ω k).2]
    simp

theorem windowWeight_even_length (ω : ℝ) (k : ℕ) :
    windowWeight ω (2*k+1) = - (-(ω^2))^k := by
  rw [windowWeight, (wave_parity ω k).1]

theorem windowWeight_closed (ω : ℝ) (j : ℕ) :
    windowWeight ω j = if j % 2 = 1 then - (-(ω^2))^(j/2) else 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hj : j = 2 * (j/2) := by omega
    rw [if_neg (by omega)]
    exact (congrArg (windowWeight ω) hj).trans (windowWeight_odd_length ω (j/2))
  · have hj : j = 2 * (j/2) + 1 := by omega
    rw [if_pos h]
    exact (congrArg (windowWeight ω) hj).trans (windowWeight_even_length ω (j/2))

/-- Sum the contribution starting at each vertex of the word. -/
def windowSum (ω : ℝ) (w : List ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.length, prefixes (w.drop i) (windowWeight ω)

theorem run_as_windowSum (ω : ℝ) (w : List ℝ) :
    (run ω w).1 = windowSum ω w := by
  induction w with
  | nil => simp [run, windowSum]
  | cons s w ih =>
    have hw : windowSum ω (s :: w) =
        prefixes (s :: w) (windowWeight ω) + windowSum ω w := by
      simp [windowSum, Finset.sum_range_succ', add_comm]
    rw [hw, prefixes_cons]
    simp only [windowWeight, zero_add, run, ih, (modes_as_prefixes ω w).1]
    have hn := prefixes_scale (-1) w (fun j => (wave ω j).1)
    simp only [neg_one_mul] at hn
    rw [hn]
    ring

/-- A finite sign word can replace every interval product by its two endpoint phases. -/
theorem interval_product (w : List ℝ) (hs : ∀ s ∈ w, s^2 = 1) (i j : ℕ) :
    ((w.drop i).take j).prod = (w.take i).prod * (w.take (i+j)).prod := by
  have hprod (u : List ℝ) (hu : ∀ s ∈ u, s^2 = 1) : u.prod^2 = 1 := by
    induction u with
    | nil => simp
    | cons s u ih =>
      rw [List.prod_cons, mul_pow, hu s (by simp), one_mul]
      apply ih
      exact fun t ht => hu t (by simp [ht])
  have hp := hprod (w.take i) (fun s hs' => hs s (List.mem_of_mem_take hs'))
  rw [List.take_add, List.prod_append, ← mul_assoc, ← sq, hp, one_mul]

/-- Exact second perturbation coefficient, for every word and real frequency.
The odd interval weights vanish and the even interval weights are explicit above. -/
theorem second_coefficient_eq_phase_windows (ω : ℝ) (w : List ℝ)
    (hs : ∀ s ∈ w, s^2 = 1) :
    (polynomialRun ω w).1.coeff 2 =
      ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range (w.drop i).length,
        (w.take i).prod * (w.take (i+(j+1))).prod * windowWeight ω j := by
  rw [(polynomial_coefficients ω w).2.2.2.1, run_as_windowSum]
  unfold windowSum prefixes
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [interval_product w hs]

theorem first_coefficient_zero (ω : ℝ) (w : List ℝ) :
    (polynomialRun ω w).1.coeff 1 = 0 := by
  induction w with
  | nil => simp [polynomialRun, coeff_one]
  | cons s w ih =>
    simp [polynomialRun, coeff_X_mul, ih, (polynomial_coefficients ω w).2.1]

/-- The sign of the window sum produces a strict improvement from the
unperturbed density in a whole punctured neighborhood of zero. -/
theorem positive_window_strict_perturbation (ω : ℝ) (w : List ℝ)
    (h : 0 < windowSum ω w) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → 1 < (polynomialRun ω w).1.eval ε := by
  let p := (polynomialRun ω w).1
  have hp₀ : p.coeff 0 = 1 := (polynomial_coefficients ω w).1
  have hp₁ : p.coeff 1 = 0 := first_coefficient_zero ω w
  have hp₂ : 0 < p.coeff 2 := by
    rwa [show p.coeff 2 = _ from (polynomial_coefficients ω w).2.2.2.1,
      run_as_windowSum]
  have hdvd : X^2 ∣ p - 1 := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    interval_cases d <;> simp [hp₀, hp₁, coeff_one]
  obtain ⟨q, hq⟩ := hdvd
  have hq₀ : 0 < q.eval 0 := by
    have heq := congrArg (fun r : ℝ[X] => r.coeff 2) hq
    have hw : (X^2 * q).coeff 2 = q.coeff 0 := by
      simpa using coeff_X_pow_mul q 2 0
    simp only [coeff_sub, coeff_one, hw] at heq
    norm_num at heq
    rw [← coeff_zero_eq_eval_zero, ← heq]
    exact hp₂
  filter_upwards [q.continuousAt.eventually (eventually_gt_nhds hq₀)] with ε hε
  intro hne
  have heq := congrArg (fun r : ℝ[X] => r.eval ε) hq
  simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X] at heq
  change 1 < p.eval ε
  have hpositive : 0 < ε^2 * q.eval ε := mul_pos (sq_pos_of_ne_zero hne) hε
  linarith

#print axioms second_coefficient_eq_phase_windows
#print axioms windowWeight_even_length
#print axioms windowWeight_odd_length
#print axioms windowWeight_closed
#print axioms positive_window_strict_perturbation

end

end ChenLin.FlipWindow
