import PurePathRecurrence
import Mathlib.Algebra.QuadraticDiscriminant

/-! Energy of the centered skew block on a finite tournament kernel. -/

namespace ChenLin.CenteredEnergy
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def hs (F G : Kernel V) : ℝ := avg fun i => avg fun j => F i j * G i j
def outer (u v : V → ℝ) : Kernel V := fun i j => u i * v j

private theorem hs_comm (F G : Kernel V) : hs F G = hs G F := by
  unfold hs
  simp only [mul_comm]

private theorem hs_sub (F G H : Kernel V) : hs (F-G) H = hs F H-hs G H := by
  simp only [hs, Pi.sub_apply, sub_mul, avg_sub]

private theorem hs_add (F G H : Kernel V) : hs (F+G) H = hs F H+hs G H := by
  simp only [hs, Pi.add_apply, add_mul, avg_add]

private theorem hs_scale (c : ℝ) (F G : Kernel V) : hs (c • F) G = c*hs F G := by
  simp only [hs, Pi.smul_apply, smul_eq_mul, mul_assoc, avg_scale]

private theorem hs_square_nonneg (F : Kernel V) : 0 ≤ hs F F :=
  average_nonneg fun i => average_nonneg fun j => mul_self_nonneg _

private theorem outer_outer (u v w z : V → ℝ) :
    hs (outer u v) (outer w z) = pair u w * pair v z := by
  have h (i j : V) : outer u v i j * outer w z i j = (u i * w i)*(v j * z j) := by
    unfold outer; ring
  simp only [hs, h, avg_scale, avg_right, pair]

private theorem hs_outer (K : Kernel V) (u v : V → ℝ) :
    hs K (outer u v) = pair u (applyK K v) := by
  have h (i j : V) : K i j * outer u v i j = u i * (K i j * v j) := by unfold outer; ring
  simp only [hs, h, avg_scale, pair, applyK]

private theorem pair_comm (u v : V → ℝ) : pair u v = pair v u := by
  unfold pair; simp only [mul_comm]

private theorem hs_sq_sub (F G : Kernel V) :
    hs (F-G) (F-G) = hs F F-2*hs F G+hs G G := by
  rw [hs_sub,hs_comm F (F-G),hs_comm G (F-G),hs_sub,hs_sub,hs_comm G F]
  ring

private theorem hs_sq_add (F G : Kernel V) :
    hs (F+G) (F+G) = hs F F+2*hs F G+hs G G := by
  rw [hs_add,hs_comm F (F+G),hs_comm G (F+G),hs_add,hs_add,hs_comm G F]
  ring

theorem energy_identity {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) :
    hs (block K) (block K) + 2 * degreeVariance K = hs (K-1) (K-1) := by
  let d := bias K
  let U := outer d (fun _ => 1)
  let T := outer (fun _ => 1) d
  have eqK : K-1 = block K + (U-T) := by
    funext i j
    simp [U,T,d,outer,block]
  have hU : hs (block K) U = 0 := by
    simp [U,hs_outer,pair,applyK,block_row hc]
  have hT : hs (block K) T = 0 := by simp [T,hs_outer,pair,block_mean hc]
  have hcross : hs (block K) (U-T) = 0 := by
    rw [hs_comm, hs_sub, hs_comm U, hs_comm T, hU, hT, sub_zero]
  rw [eqK, hs_sq_add, hcross, hs_sq_sub]
  have hd : pair d d = degreeVariance K := by simp [d,degreeVariance,pair,bias,pow_two]
  have hz : avg d = 0 := bias_mean hc
  simp only [U,T,outer_outer,hd]
  simp [pair,hz]
  <;> ring

theorem energy_le {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) :
    hs (block K) (block K) ≤ 1 - 2*degreeVariance K := by
  have hsq (i j : V) : (K i j-1)*(K i j-1) ≤ 1 :=
    by nlinarith [mul_nonneg (hr i j).1 (sub_nonneg.mpr (hr i j).2)]
  have hh : hs (K-1) (K-1) ≤ 1 := by
    calc
      _ ≤ avg (fun _ : V => avg (fun _ : V => (1:ℝ))) :=
        average_mono fun i => average_mono fun j => hsq i j
      _ = 1 := by simp
  linarith [energy_identity hc]

/-- A real skew operator spends at least twice the squared length of its
image of a unit vector in Hilbert–Schmidt energy. The comparison uses the
antisymmetric rank-two kernel built from the vector and its image. -/
theorem twice_image_le {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (u : V → ℝ) :
    2*pair (applyK (block K) u) (applyK (block K) u) ≤
      hs (block K) (block K) * pair u u := by
  let B := block K
  let v := applyK B u
  let F := outer v u - outer u v
  have huv : pair u v = 0 := block_quadratic_zero hc u
  have hvu : pair v u = 0 := (pair_comm v u).trans huv
  have hBF : hs B F = 2*pair v v := by
    unfold F
    rw [hs_comm,hs_sub,hs_comm (outer v u),hs_comm (outer u v),hs_outer,hs_outer]
    change pair v v - pair u (applyK (block K) v) = _
    have hx : pair u (applyK (block K) v) = -pair v v := block_adjoint hc u v
    linarith only [hx]
  have hFF : hs F F = 2*pair u u*pair v v := by
    unfold F
    rw [hs_sq_sub,outer_outer,outer_outer,outer_outer,huv,hvu]
    ring
  have hG : 0 ≤ pair v v := average_nonneg fun i => mul_self_nonneg _
  have hU : 0 ≤ pair u u := average_nonneg fun i => mul_self_nonneg _
  by_cases hV : pair v v = 0
  · change 2*pair v v ≤ _
    rw [hV,mul_zero]
    exact mul_nonneg (hs_square_nonneg B) hU
  have hd : ∀ x : ℝ, 0 ≤ hs B B * (x*x) + (-2*hs B F)*x + hs F F := by
    intro x
    have h := hs_square_nonneg (x • B - F)
    rw [hs_sq_sub,hs_scale,hs_comm B,hs_scale,hs_scale] at h
    linarith only [h]
  have hD := discrim_le_zero hd
  rw [discrim, hBF, hFF] at hD
  have hv : 0 < pair v v := lt_of_le_of_ne hG (Ne.symm hV)
  change 2*pair v v ≤ hs B B * pair u u
  by_contra! hn
  nlinarith only [hD,mul_pos hv (sub_pos.mpr hn)]

theorem image_variance_bound {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (u : V → ℝ) :
    pair (applyK (block K) u) (applyK (block K) u) ≤
      (1/2-degreeVariance K) * pair u u := by
  have hu : 0 ≤ pair u u := average_nonneg fun i => mul_self_nonneg _
  nlinarith only [twice_image_le hc u, mul_le_mul_of_nonneg_right (energy_le hc hr) hu]

#print axioms energy_identity
#print axioms image_variance_bound
end
end ChenLin.CenteredEnergy
