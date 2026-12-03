import PathThreshold
import CyclicModeRotation

/-! The closed-form upper bound for the original finite-host path threshold. -/

namespace ChenLin.PathThreshold
open Filter ChenLin.CyclicMode
open scoped Topology

/-- The finite cyclic kernels realize all frequencies below 2/π. The endpoint
is only used after passing to a limit. -/
theorem liminf_upper : liminf ratio atTop ≤ (1-4/Real.pi^2)/2 := by
  let e := 2/Real.pi
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := by
    dsimp [e]; apply (div_lt_iff₀ Real.pi_pos).2; linarith [Real.pi_gt_three]
  have ht : Tendsto (fun ω : ℝ => (1-ω^2)/2) (𝓝[<] e) (𝓝 ((1-e^2)/2)) :=
    (show ContinuousAt (fun ω : ℝ => (1-ω^2)/2) e by fun_prop).continuousWithinAt
  have hpos : ∀ᶠ ω : ℝ in 𝓝[<] e, 0 < ω :=
    (eventually_gt_nhds he).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ ω : ℝ in 𝓝[<] e, liminf ratio atTop ≤ (1-ω^2)/2 := by
    filter_upwards [hpos, self_mem_nhdsWithin (s := Set.Iio e)] with ω h0 hω
    obtain ⟨m,D,h⟩ := interior_rotation_of_lt h0.le hω
    have h1 : ω < 1 := lt_trans hω he1
    have hy : ω^2 < 1 := by nlinarith [mul_pos (show 0 < 1-ω by linarith) (show 0 < 1+ω by linarith)]
    let : LinearOrder (ZMod (size m)) := LinearOrder.lift' ZMod.val (ZMod.val_injective _)
    exact upper_of_rotation D h hy
  have hend := ge_of_tendsto ht hu
  have heq : (1-e^2)/2 = (1-4/Real.pi^2)/2 := by norm_num [e, div_pow]
  exact hend.trans_eq heq

#print axioms liminf_upper
end ChenLin.PathThreshold


