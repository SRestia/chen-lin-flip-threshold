import LongBoxInequalities

/-! Analytic implications of the rational geometric-rate and log-gain
checks for each box in the variance parameter. -/
namespace ChenLin.LongBoxRates
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.GeometricMajorant ChenLin.LongBoxInequalities ChenLin.ShortGram
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

abbrev plow : ℝ := 84/25

theorem small_rate_range {q : ℝ} (hq : q ∈ Set.Icc 0 0.23) : rate q ∈ Set.Ioc 0 1 := by
  have h1 := constants.2.1
  have h0 := constants.1
  unfold rate
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h1.le hq.1,hq.2,sq_nonneg q]
  · nlinarith only [mul_nonneg hq.1 (show 0 ≤ c-q/5 by linarith [hq.2])]

private theorem relax_exponent {S R L : ℝ} {k : ℕ} (hS : S ∈ Set.Ioc 0 1)
    (h : R^k*L ≤ S^((k:ℝ)+1-plow)) : R^k*L ≤ S^((k:ℝ)+1-P) :=
  h.trans (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2 (by unfold plow; linarith [constants.2.2.1]))

theorem cubic_box_rate {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) {lo hi κ B : ℝ}
    (hlo : 0≤lo) (hq : degreeVariance K ∈ Set.Icc lo hi) (hhi : hi≤0.23)
    (hκ : κ ∈ Set.Icc 0 1) (hB : supportBound (degreeVariance K) ≤ B)
    (hlin : 0≤2*κ-1-κ^2*hi)
    (htest : 0 ≤ 1-κ*(1+B)+κ*lo*(2*κ-1-κ^2*hi)) (n : ℕ) :
    mass K (n+1) ≤ (1-κ*degreeVariance K)^n := by
  let q := degreeVariance K
  let b := supportBound q
  have hq0 : 0≤q := hlo.trans hq.1
  have hκ0 := hκ.1
  have hR : 0<1-κ*q := by nlinarith only [mul_le_mul_of_nonneg_right hκ.2 hq0,hq.2,hhi]
  apply cubic_geometric_sharp hc hr (by linarith [hq.2]) hR.le
    (by linarith [mul_nonneg hκ0 hq0]) (by nlinarith only [mul_le_mul_of_nonneg_right hκ.2 hq0])
  change 0≤(1-κ*q)^3-(1-κ*q)^2+(q+b)*(1-κ*q)-b
  have hb : 0 ≤ 1-κ-κ*b+κ*q*(2*κ-1-κ^2*q) := by
    change b≤B at hB
    have hv : 0≤hi-q := sub_nonneg.mpr hq.2
    nlinarith only [htest,mul_nonneg hκ0 (sub_nonneg.mpr hB),
      mul_nonneg (mul_nonneg hκ0 (sub_nonneg.mpr hq.1)) hlin,
      mul_nonneg (mul_nonneg (mul_nonneg hκ0 hq0) (sq_nonneg κ)) hv]
  nlinarith only [mul_nonneg hq0 hb]

theorem medium_cut {q lo hi κ e γ : ℝ} {k : ℕ} (hlo : 0≤lo)
    (hq : q ∈ Set.Icc lo hi) (hhi : hi≤0.23) (hk : 3≤k)
    (hκ : κ≤1) (hwκ : 0.712-lo/5≤κ)
    (he0 : 0≤e)
    (he : e ≤ (plow-1)*(κ+κ^2*lo/2) +
      ((k:ℝ)+1-plow)*(κ-(0.712-lo/5))/(1-(0.712-lo/5)*lo))
    (hγ : γ≤e+e^2*lo/2) :
    0<1-κ*q ∧ 1-κ*q≤rate q ∧ (1-κ*q)^k*(1+γ*q)≤(rate q)^((k:ℝ)+1-P) := by
  let w := 0.712-lo/5
  have hq0 := hlo.trans hq.1
  have hR : 0<1-κ*q := by nlinarith only [mul_le_mul_of_nonneg_right hκ hq0,hq.2,hhi]
  have hw : 0≤w := by dsimp [w]; linarith [hq.1,hq.2]
  have hS : 1-w*q≤rate q := by
    dsimp [w,rate]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq.1) hq0,mul_le_mul_of_nonneg_right constants.2.1.le hq0]
  have hrs : 1-κ*q≤rate q := by
    change w≤κ at hwκ
    linarith only [hS,mul_le_mul_of_nonneg_right hwκ hq0]
  have hS1 := small_rate_range ⟨hq0,hq.2.trans hhi⟩
  obtain ⟨ha,hd⟩ := box_log_bounds hlo hq.1 hw hwκ hR hS
  refine ⟨hR,hrs,relax_exponent hS1 ?_⟩
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  apply base_comparison hR hS1.1 hlo hq.1 (by norm_num : 1≤plow) (by dsimp [plow]; linarith)
    ha hd he0 _ hγ
  dsimp [w] at *
  convert he using 1 <;> ring

theorem near_cut {q lo e γ : ℝ} {k : ℕ} (hlo : 0≤lo) (hlq : lo≤q)
    (hhi : q≤0.23) (hk : 3≤k) (he0 : 0≤e) (he : e≤(plow-1)*0.711) (hγ : γ≤e+e^2*lo/2) :
    0<1-c*q ∧ 1-c*q≤rate q ∧ (1-c*q)^k*(1+γ*q)≤(rate q)^((k:ℝ)+1-P) := by
  have hq0 := hlo.trans hlq
  have hc0 : 0≤c := by linarith [constants.1]
  have hR : 0<1-c*q := by nlinarith only [constants.2.1,mul_le_mul_of_nonneg_right constants.2.1.le hq0,hhi]
  have hrs : 1-c*q≤rate q := by unfold rate; nlinarith [sq_nonneg q]
  have ha : q*0.711 ≤ -Real.log (1-c*q) := by
    have h := Real.log_le_sub_one_of_pos hR
    nlinarith only [h,mul_le_mul_of_nonneg_right constants.1.le hq0]
  have hd : q*0 ≤ Real.log (rate q)-Real.log (1-c*q) := by
    linarith only [Real.log_le_log hR hrs]
  have hS := small_rate_range ⟨hq0,hhi⟩
  refine ⟨hR,hrs,relax_exponent hS ?_⟩
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  exact base_comparison hR hS.1 hlo hlq (by norm_num) (by dsimp [plow]; linarith)
    ha hd he0 (by simpa using he) hγ

#print axioms cubic_box_rate
#print axioms medium_cut
#print axioms near_cut
end
end ChenLin.LongBoxRates
