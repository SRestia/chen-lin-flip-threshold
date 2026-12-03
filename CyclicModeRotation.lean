import CyclicModeFrequency
import FiniteModePerturbation

namespace ChenLin.CyclicMode
open scoped BigOperators
open Finset ChenLin.FiniteMode
noncomputable section

variable {N : ℕ} [NeZero N]
private abbrev χ (u : ZMod N) := ZMod.stdAddChar u
private theorem ns (u : ZMod N) : Complex.normSq (χ u) = 1 := by
  exact Circle.normSq_coe _

def K (A : Finset (ZMod N)) (i j : ZMod N) : ℝ :=
  (if j-i ∈ A then 1 else 0) - (if i-j ∈ A then 1 else 0)

private theorem action (A : Finset (ZMod N)) (i : ZMod N) (f : ZMod N → ℝ) :
    ∑ j, K A i j * f j = ∑ u ∈ A, (f (i+u) - f (i-u)) := by
  classical
  simp only [K, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => if j-i ∈ A then f j else 0)]
    simp [sum_ite_mem]
  · rw [← Equiv.sum_comp (Equiv.subLeft i) (fun j => if i-j ∈ A then f j else 0)]
    simp [sum_ite_mem]

private theorem char_shift (i u : ZMod N) :
    (χ (i+u)).re - (χ (i-u)).re = -2 * (χ i).im * (χ u).im ∧
    (χ (i+u)).im - (χ (i-u)).im = 2 * (χ i).re * (χ u).im := by
  change (ZMod.stdAddChar (i+u)).re - (ZMod.stdAddChar (i-u)).re = _ ∧ _
  simp only [χ, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, ns, div_one]
  constructor <;> ring

private theorem moments (hN : 2 < N) :
    (∑ i : ZMod N, (χ i).re) = 0 ∧ (∑ i : ZMod N, (χ i).im) = 0 ∧
    2 * (∑ i : ZMod N, (χ i).re * (χ i).re) = N ∧
    (∑ i : ZMod N, (χ i).re * (χ i).im) = 0 := by
  have ht (a : ℕ) (ha : a < N) (hpos : a ≠ 0) : (a : ZMod N) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    simp [ZMod.val_natCast_of_lt ha, hpos] at e
  have h2 : (2 : ZMod N) ≠ 0 := ht 2 hN (by decide)
  have h1 : (1 : ZMod N) ≠ 0 := by simpa using ht 1 (by omega) (by decide)
  have hs (t : ZMod N) (hn : t ≠ 0) : ∑ i : ZMod N, χ (t * i) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hn)
  have s1 := hs 1 h1
  simp only [one_mul] at s1
  have s2 := hs 2 h2
  simp only [two_mul, χ, AddChar.map_add_eq_mul] at s2
  have r1 := congrArg Complex.re s1
  have i1 := congrArg Complex.im s1
  have r2 := congrArg Complex.re s2
  have i2 := congrArg Complex.im s2
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.zero_re,
    Complex.zero_im, sum_sub_distrib, sum_add_distrib] at r1 i1 r2 i2
  refine ⟨r1,i1,?_,?_⟩
  · have hnorm := Finset.sum_congr (s₁ := (univ : Finset (ZMod N))) rfl
        (fun i _ => (Complex.normSq_apply (χ i)).symm.trans (ns i))
    simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hnorm
    change _ - _ = 0 at r2
    dsimp [χ] at hnorm ⊢
    linarith
  · simpa only [χ, mul_comm, ← two_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using i2

private theorem weighted_action (A : Finset (ZMod N)) (i : ZMod N) (a b : ℝ) (f : ZMod N → ℝ) :
    ∑ j, (b * K A i j) * (a * f j) = (b*a) * ∑ u ∈ A, (f (i+u) - f (i-u)) := by
  rw [← action]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def frequencyOf (A : Finset (ZMod N)) : ℝ := (2 * ∑ u ∈ A, (χ u).im) / N

/-- A finite circulation with antisymmetric increments diagonalizes on the first
character. Scaling its entries by `b` scales the rotation frequency by `b`. -/
def rotation (hN : 2 < N) (A : Finset (ZMod N)) (b : ℝ) :
    Rotation (ZMod N) (b * frequencyOf A) where
  base i j := b * K A i j
  h i := Real.sqrt 2 * (χ i).re
  g i := -(Real.sqrt 2) * (χ i).im
  skew i j := by dsimp [K]; ring
  row i := by
    unfold avg
    have ha := action A i (fun _ => (1:ℝ))
    simp only [mul_one, sub_self, sum_const_zero] at ha
    rw [← Finset.mul_sum, ha, mul_zero, zero_div]
  rot_h i := by
    unfold avg
    rw [weighted_action]
    simp_rw [(char_shift i _).1]
    rw [← Finset.mul_sum]
    simp [frequencyOf, ZMod.card]
    ring
  rot_g i := by
    unfold avg
    rw [weighted_action]
    simp_rw [(char_shift i _).2]
    rw [← Finset.mul_sum]
    simp [frequencyOf, ZMod.card]
    ring
  mean_h := by simp [avg, ← Finset.mul_sum, (moments hN).1]
  mean_g := by simp [avg, ← Finset.mul_sum, (moments hN).2.1]
  moment_hh := by
    have h (i : ZMod N) : Real.sqrt 2 * (χ i).re * (Real.sqrt 2 * (χ i).re)
        = 2 * ((χ i).re * (χ i).re) := by
      rw [show Real.sqrt 2 * (χ i).re * (Real.sqrt 2 * (χ i).re) =
        (Real.sqrt 2)^2 * ((χ i).re * (χ i).re) by ring, Real.sq_sqrt (by norm_num)]
    simp only [avg, h, ← Finset.mul_sum, (moments hN).2.2.1, ZMod.card]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    exact div_self hn
  moment_hg := by
    have h (i : ZMod N) : Real.sqrt 2 * (χ i).re * (-(Real.sqrt 2) * (χ i).im)
        = -(Real.sqrt 2)^2 * ((χ i).re * (χ i).im) := by ring
    simp only [avg,h, ← Finset.mul_sum,(moments hN).2.2.2,mul_zero,zero_div]

theorem rotation_interior (hN : 2 < N) (A : Finset (ZMod N)) (b : ℝ) (hb : |b| < 1)
    (i j : ZMod N) : |(rotation hN A b).base i j| < 1 := by
  change |b * K A i j| < 1
  unfold K
  split_ifs <;> simp_all

abbrev size (m : ℕ) := 2*m+3

/-- Positive cyclic increments, one for each integer from 1 through m+1. -/
def steps (m : ℕ) : Finset (ZMod (size m)) :=
  (range (m+1)).image (fun j => ((j+1 : ℕ) : ZMod (size m)))

private theorem chi_nat_im (m j : ℕ) : (χ ((j+1 : ℕ) : ZMod (size m))).im =
    Real.sin ((2*((j:ℝ)+1))*angle m) := by
  rw [show χ ((j+1 : ℕ) : ZMod (size m)) =
      Complex.exp ((2 * Real.pi * Complex.I * (j+1)) / size m) by
        simpa [χ,ZMod.stdAddChar_apply] using ZMod.toCircle_natCast (N := size m) (j+1)]
  rw [show ((2 * (Real.pi : ℂ) * Complex.I * (j+1)) / size m) =
    (((2*((j:ℝ)+1))*angle m : ℝ) : ℂ) * Complex.I by
      simp only [angle, order, size, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_natCast, Complex.ofReal_one]
      ring]
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem steps_frequency (m : ℕ) : frequencyOf (steps m) = frequency m := by
  unfold frequencyOf steps frequency
  rw [Finset.sum_image]
  · simp_rw [chi_nat_im]
    simp [size, order]
    ring
  · intro a ha b hb hab
    have ha' : a+1 < size m := by dsimp [size]; simp at ha; omega
    have hb' : b+1 < size m := by dsimp [size]; simp at hb; omega
    have hv := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
    omega

/-- Each frequency appearing in the sine sum has a finite rotation model with a
strictly interior base after multiplication by any scalar of magnitude below one. -/
theorem has_rotation (m : ℕ) (b : ℝ) (hb : |b| < 1) :
    ∃ D : Rotation (ZMod (size m)) (b * frequency m), ∀ i j, |D.base i j| < 1 := by
  rw [← steps_frequency]
  have hN : 2 < size m := by dsimp [size]; omega
  exact ⟨rotation hN (steps m) b, rotation_interior hN (steps m) b hb⟩

#print axioms has_rotation
theorem interior_rotation_of_lt {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω < 2 / Real.pi) :
    ∃ (m : ℕ) (D : Rotation (ZMod (size m)) ω), ∀ i j, |D.base i j| < 1 := by
  obtain ⟨m, hm⟩ := (frequency_tendsto.eventually (lt_mem_nhds hω)).exists
  have hp : 0 < frequency m := lt_of_le_of_lt h0 hm
  have hb : |ω / frequency m| < 1 := by
    rw [abs_of_nonneg (div_nonneg h0 hp.le), div_lt_one hp]
    exact hm
  refine ⟨m, ?_⟩
  let P := fun x : ℝ => ∃ D : Rotation (ZMod (size m)) x, ∀ i j, |D.base i j| < 1
  exact (congrArg P (div_mul_cancel₀ ω hp.ne')).mp (has_rotation m (ω / frequency m) hb)

open ChenLin.FiniteHost ChenLin.FlipWindow in
/-- Positivity of the finite-word window sum at any interior frequency is
witnessed by a finite ordinary loopless tournament. -/
theorem window_finite_witness {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω < 2 / Real.pi)
    (w : List Bool) (hwin : 0 < windowSum ω (w.map ChenLin.FiniteMode.sign)) :
    ∃ (t m : ℕ) (R : (ZMod (size t) × Fiber m) → (ZMod (size t) × Fiber m) → Prop),
      (∀ x, ¬ R x x) ∧ (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      (1/2 : ℝ)^w.length <
        (Nat.card {p : Fin (w.length+1) → ZMod (size t) × Fiber m // ArcPreserving R w p} : ℝ) /
          (Fintype.card (ZMod (size t) × Fiber m) : ℝ)^(w.length+1) := by
  obtain ⟨t,D,hD⟩ := interior_rotation_of_lt h0 hω
  classical
  let : LinearOrder (ZMod (size t)) := LinearOrder.lift' ZMod.val (ZMod.val_injective _)
  exact ⟨t, D.strict_witness hD w hwin⟩

#print axioms interior_rotation_of_lt
#print axioms window_finite_witness
end
end ChenLin.CyclicMode
