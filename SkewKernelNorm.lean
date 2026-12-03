import Mathlib

/-! Sharp two-dimensional angular estimate for real skew tournament kernels. -/
namespace ChenLin.SkewNorm
open MeasureTheory Set Finset Real
open scoped Interval BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

private def layer (x : ℝ) : ℝ → ℝ := (Set.Ioc (-1 : ℝ) x).indicator (fun _ => 1)
private theorem layer_int (x : ℝ) : Integrable (layer x) := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact integrableOn_const (by simp [Real.volume_Ioc])
private theorem integral_layer (x : ℝ) (hx : -1 ≤ x) : (∫ t, layer x t) = x+1 := by
  simp [layer, integral_indicator measurableSet_Ioc, Real.volume_real_Ioc_of_le hx]
private theorem layer_min (x y t : ℝ) : layer (min x y) t = layer x t * layer y t := by
  simp only [layer, Set.indicator_apply, Set.mem_Ioc, le_min_iff]
  split_ifs <;> simp_all

private theorem real_cnd (w x : ι → ℝ) (hw : ∑ i, w i = 0) (hx : ∀ i, -1 ≤ x i) :
    ∑ i, ∑ j, (w i*w j)*|x i-x j| ≤ 0 := by
  classical
  have hmin : 0 ≤ ∑ i, ∑ j, w i*w j*(min (x i) (x j)+1) := by
    have h (i j : ι) : w i*w j*(min (x i) (x j)+1) =
        ∫ t : ℝ, (w i*w j)* layer (min (x i) (x j)) t := by
      rw [integral_const_mul, integral_layer _ (le_min (hx _) (hx _))]
    simp_rw [h]
    let F (i j : ι) (t : ℝ) := w i * w j * layer (min (x i) (x j)) t
    have intF (i j : ι) : Integrable (F i j) := (layer_int _).const_mul _
    change 0 ≤ ∑ i, ∑ j, ∫ t : ℝ, F i j t
    simp_rw [← integral_finsetSum _ (fun j _ => intF _ j)]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => intF i j))]
    apply integral_nonneg
    intro t
    have he : (∑ i, ∑ j, F i j t) = (∑ i, w i*layer (x i) t)^2 := by
      rw [sq, Finset.sum_mul]
      apply sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro j _
      dsimp [F]; rw [layer_min]; ring
    change 0 ≤ ∑ i, ∑ j, F i j t
    rw [he]; exact sq_nonneg _
  have ha (i j : ι) : w i*w j*|x i-x j| =
      (w i*(x i+1))*w j + w i*(w j*(x j+1)) - 2*(w i*w j*(min (x i) (x j)+1)) := by
    rcases le_total (x i) (x j) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [ha, sum_sub_distrib, sum_add_distrib, ← mul_sum, hw, mul_zero, sum_const_zero,
    zero_add, ← sum_mul]
  rw [hw]
  nlinarith

private theorem abs_sin_integral (a : ℝ) :
    (∫ t in 0..π, |sin (a+t)|) = 2 := by
  have hp : Function.Periodic (fun t : ℝ => |sin t|) π := by
    intro t; simp [sin_add_pi]
  change (∫ t in 0..π, (fun u : ℝ => |sin u|) (a+t)) = 2
  rw [intervalIntegral.integral_comp_add_left (fun u : ℝ => |sin u|) a, add_zero, hp.intervalIntegral_add_eq a 0, zero_add]
  calc
    _ = ∫ t in 0..π, sin t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
        ((Set.uIcc_of_le pi_pos.le ▸ ht).1) ((Set.uIcc_of_le pi_pos.le ▸ ht).2))
    _ = 2 := by rw [integral_sin,cos_zero,cos_pi]; norm_num

private theorem chord_integral (a b : ℝ) :
    (∫ t in 0..π, |cos (2*a+t)-cos (2*b+t)|) = 4 * |sin (a-b)| := by
  have h (t : ℝ) : |cos (2*a+t)-cos (2*b+t)| =
      |sin (a+b+t)| * (2*|sin (a-b)|) := by
    rw [cos_sub_cos,show (2*a+t+(2*b+t))/2 = a+b+t by ring,
      show (2*a+t-(2*b+t))/2 = a-b by ring,abs_mul,abs_mul]
    norm_num
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const,abs_sin_integral]
  ring

private theorem int_sum (f : ι → ι → ℝ → ℝ) (hf : ∀ i j, Continuous (f i j)) :
    (∫ t in 0..π, ∑ i, ∑ j, f i j t) = ∑ i, ∑ j, ∫ t in 0..π, f i j t := by
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl; intro i _
    exact intervalIntegral.integral_finsetSum (fun j _ => (hf _ _).intervalIntegrable _ _)
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

private theorem sine_cnd (w x : ι → ℝ) (hw : ∑ i, w i = 0) :
    ∑ i, ∑ j, w i*w j*|sin (x i-x j)| ≤ 0 := by
  let F (i j : ι) (t : ℝ) := w i*w j*|cos (2*x i+t)-cos (2*x j+t)|
  have hc (i j : ι) : Continuous (F i j) := by dsimp [F]; fun_prop
  have h : (∫ t in 0..π, ∑ i, ∑ j, F i j t) ≤ ∫ _ in (0:ℝ)..π, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on pi_pos.le
    · apply Continuous.intervalIntegrable; fun_prop
    · exact continuous_const.intervalIntegrable _ _
    · intro t _
      exact real_cnd w (fun i => cos (2*x i+t)) hw (fun _ => neg_one_le_cos _)
  rw [int_sum F hc] at h
  dsimp only [F] at h
  simp_rw [intervalIntegral.integral_const_mul,chord_integral,
    show ∀ i j : ι, w i*w j*(4 * |sin (x i-x j)|) = 4*(w i*w j*|sin (x i-x j)|) by intros; ring,
    ← Finset.mul_sum] at h
  simp only [intervalIntegral.integral_zero] at h
  linarith

private def energy (w x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*|sin (x i-y j)|

private theorem shift_bound (w x : ι → ℝ) (t : ℝ) :
    2 * energy w x x ≤ energy w x (fun i => x i+t) + energy w (fun i => x i+t) x := by
  let v : ι ⊕ ι → ℝ := Sum.elim w (fun i => -w i)
  let y : ι ⊕ ι → ℝ := Sum.elim x (fun i => x i+t)
  have hv : ∑ i, v i = 0 := by simp [v,Fintype.sum_sum_type]
  have h := sine_cnd v y hv
  simp only [v,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    neg_mul,mul_neg,neg_mul, sum_neg_distrib,
    sum_add_distrib,add_sub_add_right_eq_sub] at h
  unfold energy
  linarith

/-- Conditional negative definiteness of the chord length implies that a circle
measure has maximal mean chord length when it is invariant under rotation. -/
theorem sine_energy_le (w x : ι → ℝ) :
    π * energy w x x ≤ 2 * (∑ i, w i)^2 := by
  let F (i j : ι) (t : ℝ) := w i*w j*(|sin (x i-(x j+t))| + |sin (x i+t-x j)|)
  have hc (i j : ι) : Continuous (F i j) := by dsimp [F]; fun_prop
  have h : (∫ _ in (0:ℝ)..π, 2 * energy w x x) ≤ ∫ t in (0:ℝ)..π, ∑ i, ∑ j, F i j t := by
    apply intervalIntegral.integral_mono_on pi_pos.le
    · exact continuous_const.intervalIntegrable _ _
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t _
      simpa only [F, mul_add, sum_add_distrib, energy] using shift_bound w x t
  rw [int_sum F hc, intervalIntegral.integral_const] at h
  have iF (i j : ι) : (∫ t in (0:ℝ)..π, F i j t) = 4 * w i * w j := by
    have q (t : ℝ) : F i j t = (w i*w j) *
        (|sin ((x j-x i)+t)| + |sin ((x i-x j)+t)|) := by
      dsimp [F]
      rw [show x i-(x j+t) = -((x j-x i)+t) by ring,sin_neg,abs_neg]
      rw [show x i+t-x j = (x i-x j)+t by ring]
    simp_rw [q,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add,abs_sin_integral,abs_sin_integral]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  simp_rw [iF, ← mul_sum] at h
  simp only [sub_zero,smul_eq_mul] at h
  rw [← sum_mul, ← mul_sum] at h
  nlinarith

def action (w : ι → ℝ) (A : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, w j * A i j * v j

def squareNorm (w v : ι → ℝ) : ℝ := ∑ i, w i * (v i)^2

private def bilinear (w : ι → ℝ) (A : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*A i j*(u i*v j)

private theorem double_abs_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : ι → ι → ℝ) (hs : ∀ i j, A j i = -A i j) (ha : ∀ i j, |A i j| ≤ 1)
    (u v : ι → ℝ) : 2 * |bilinear w A u v| ≤
      ∑ i, ∑ j, (w i*w j)*|u i*v j-v i*u j| := by
  let F (i j : ι) := w i * w j * A i j * (u i*v j - v i*u j)
  have flip : (∑ i, ∑ j, w i*w j*A i j*(v i*u j)) = -bilinear w A u v := by
    rw [sum_comm]; unfold bilinear
    simp only [← sum_neg_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [hs i j]; ring
  have e : (∑ i, ∑ j, F i j) = 2*bilinear w A u v := by
    dsimp only [F]; simp only [mul_sub,sum_sub_distrib,flip]
    unfold bilinear; ring
  have bnd (i j : ι) : |F i j| ≤ (w i*w j)*|u i*v j-v i*u j| := by
    dsimp only [F]; simp only [abs_mul,abs_of_nonneg (hw _)]
    have hk := mul_le_mul_of_nonneg_left (ha i j) (mul_nonneg (hw i) (hw j))
    simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg (u i*v j-v i*u j))
  calc
    _ = |∑ i, ∑ j, F i j| := by rw [e,abs_mul]; norm_num
    _ ≤ ∑ i, |∑ j, F i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |F i j| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => bnd _ _))

private theorem mean_sq_le (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    (∑ i, w i*r i)^2 ≤ ∑ i, w i*(r i)^2 := by
  let c := ∑ i, w i*r i
  have h := sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hw i) (sq_nonneg (r i-c)))
  have e (i : ι) : w i*(r i-c)^2 = w i*(r i)^2 - (w i*r i)*(2*c) + w i*c^2 := by ring
  simp_rw [e, sum_add_distrib,sum_sub_distrib,← sum_mul,h1, one_mul] at h
  change c^2 ≤ _
  change 0 ≤ _ - c * (2*c) + c^2 at h
  linarith

theorem bilinear_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (A : ι → ι → ℝ) (hs : ∀ i j, A j i = -A i j) (ha : ∀ i j, |A i j| ≤ 1)
    (u v : ι → ℝ) :
    π * |bilinear w A u v| ≤ squareNorm w u + squareNorm w v := by
  let z (i : ι) : ℂ := ⟨u i,v i⟩
  let r (i : ι) := ‖z i‖
  let θ (i : ι) := (z i).arg
  have det (i j : ι) : u i*v j-v i*u j = r i * r j * sin (θ j-θ i) := by
    have hc (k : ι) : r k * cos (θ k) = u k := Complex.norm_mul_cos_arg _
    have hs' (k : ι) : r k * sin (θ k) = v k := Complex.norm_mul_sin_arg _
    rw [sin_sub, ← hc i, ← hs' i, ← hc j, ← hs' j]
    ring
  have hdet (i j : ι) : w i*w j*|u i*v j-v i*u j| =
      (w i*r i)*(w j*r j)*|sin (θ i-θ j)| := by
    rw [det,show θ j-θ i = -(θ i-θ j) by ring, sin_neg,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (norm_nonneg (z i)),abs_of_nonneg (norm_nonneg (z j))]
    ring
  have bd := double_abs_le w hw A hs ha u v
  simp_rw [hdet] at bd
  change 2 * |bilinear w A u v| ≤ energy (fun i => w i*r i) θ θ at bd
  have hE := sine_energy_le (fun i => w i*r i) θ
  have hm := mean_sq_le w r hw h1
  have he : (∑ i, w i*(r i)^2) = squareNorm w u + squareNorm w v := by
    unfold squareNorm; rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    have hl := Complex.normSq_apply (z i)
    rw [Complex.normSq_eq_norm_sq] at hl
    change ‖z i‖^2 = u i*u i + v i*v i at hl
    change w i*‖z i‖^2 = _
    rw [hl]; ring
  rw [he] at hm
  nlinarith [mul_le_mul_of_nonneg_left bd pi_pos.le]

/-- On a finite probability space, every real skew kernel bounded in absolute
value by one has operator norm at most `2/π` in its weighted Euclidean norm. -/
theorem skew_kernel_square_norm (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (A : ι → ι → ℝ) (hs : ∀ i j, A j i = -A i j) (ha : ∀ i j, |A i j| ≤ 1)
    (v : ι → ℝ) : squareNorm w (action w A v) ≤ (2/π)^2 * squareNorm w v := by
  let y := action w A v
  let c := π / 2
  have hh := bilinear_bound w hw h1 A hs ha (fun i => c*y i) v
  have e : bilinear w A (fun i => c*y i) v = c * squareNorm w y := by
    unfold bilinear squareNorm; rw [mul_sum]
    apply sum_congr rfl; intro i _
    calc
      _ = (c * w i * y i) * ∑ j, w j*A i j*v j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = _ := by change (c*w i*y i)*y i = _; ring
  have q : squareNorm w (fun i => c*y i) = c^2 * squareNorm w y := by
    unfold squareNorm; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [e,q] at hh
  have hy : 0 ≤ squareNorm w y := sum_nonneg (fun i _ => mul_nonneg (hw _) (sq_nonneg _))
  rw [abs_of_nonneg (mul_nonneg (by dsimp [c]; positivity) hy)] at hh
  change squareNorm w y ≤ _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  dsimp [c] at hh
  nlinarith

#print axioms skew_kernel_square_norm
end
end ChenLin.SkewNorm
