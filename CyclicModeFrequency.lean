import Mathlib

/-! The first Fourier sine coefficient of the regular odd cyclic tournament. -/
namespace ChenLin.CyclicMode
open Filter Real Finset
open scoped Topology
noncomputable section

/-- The cyclic host has order `2m+3` and its positive steps are `1,...,m+1`. -/
def order (m : ℕ) : ℝ := 2 * (m : ℝ) + 3

def angle (m : ℕ) : ℝ := π / order m

def frequency (m : ℕ) : ℝ :=
  (2 / order m) * ∑ j ∈ range (m+1), sin ((2*((j:ℝ)+1))*angle m)

private theorem telescope (n : ℕ) (x : ℝ) :
    2 * sin x * (∑ j ∈ range n, sin ((2*((j:ℝ)+1))*x)) =
      cos x - cos ((2*(n:ℝ)+1)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    let a := (2*((n:ℝ)+1))*x
    have h₁ : (2*(n:ℝ)+1)*x = a - x := by dsimp [a]; ring
    have h₂ : (2*((n:ℝ)+1)+1)*x = a + x := by dsimp [a]; ring
    change cos x - cos ((2*(n:ℝ)+1)*x) + 2*sin x*sin a =
      cos x - cos ((2*((n:ℝ)+1)+1)*x)
    rw [h₁,h₂,cos_sub,cos_add]
    ring

theorem frequency_eq (m : ℕ) :
    frequency m = (1 + cos (angle m))/(π * sinc (angle m)) := by
  have hN : 1 < order m := by unfold order; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx : 0 < angle m := div_pos pi_pos (by linarith)
  have hxp : angle m < π := by
    unfold angle
    exact (div_lt_iff₀ (by linarith : 0 < order m)).2 (by nlinarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi hx hxp
  have he : (2 * ((m+1 : ℕ) : ℝ) + 1) * angle m = π := by
    push_cast
    rw [show 2*((m:ℝ)+1)+1 = order m by unfold order; ring]
    unfold angle
    field_simp [show order m ≠ 0 by linarith]
  have ht := telescope (m+1) (angle m)
  rw [he, cos_pi] at ht
  rw [sinc_of_ne_zero hx.ne', frequency]
  have hxN : angle m * order m = π := by
    unfold angle
    field_simp [show order m ≠ 0 by linarith]
  field_simp [hs.ne', hx.ne', pi_ne_zero, show order m ≠ 0 by linarith]
  nlinarith [congrArg (fun y : ℝ => π * y) ht,
    congrArg (fun y : ℝ => y * (1 + cos (angle m))) hxN]

theorem frequency_tendsto : Tendsto frequency atTop (𝓝 (2/π)) := by
  have ho : Tendsto order atTop atTop := by
    unfold order
    exact tendsto_atTop_add_const_right _ (3:ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hx : Tendsto angle atTop (𝓝 0) := tendsto_const_nhds.div_atTop ho
  have hc := (continuous_cos.tendsto (0:ℝ)).comp hx
  have hs := (continuous_sinc.tendsto (0:ℝ)).comp hx
  simp only [cos_zero, sinc_zero] at hc hs
  simp_rw [funext frequency_eq]
  convert ((tendsto_const_nhds (x := (1:ℝ))).add hc).div (tendsto_const_nhds.mul hs)
    (by simp : π * 1 ≠ 0) using 1 <;> first | rfl | norm_num

#print axioms frequency_eq
#print axioms frequency_tendsto
end
end ChenLin.CyclicMode
