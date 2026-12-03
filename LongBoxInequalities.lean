import GeometricMajorant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real inequalities used to turn rational interval checks for long
segments into bounds at every real parameter in the same box. -/

namespace ChenLin.LongBoxInequalities
open scoped BigOperators
noncomputable section

theorem log_lower {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    x+x^2/2 ≤ -Real.log (1-x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx.1).trans_lt hx.2)
  have hx0 := hx.1
  have hs := h.summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg hx0 _) (by positivity))
  rw [h.tsum_eq] at hs
  norm_num [Finset.sum_range_succ] at hs
  exact hs

theorem log_gap {u r : ℝ} (hr : 0<r) (hu : 0<u) :
    (u-r)/u ≤ Real.log u-Real.log r := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hu)
  rw [Real.log_div hr.ne' hu.ne'] at h
  rw [sub_div,div_self hu.ne']
  linarith only [h]

/-- On q∈[lo,hi], use the lower quadratic term on the bare rate.
The improvement S/R is measured by an exact first-order log gap. -/
theorem box_log_bounds {q lo κ w S : ℝ} (hl : 0≤lo) (hlq : lo≤q)
    (hw : 0≤w) (hwκ : w≤κ) (hR : 0<1-κ*q) (hS : 1-w*q≤S) :
    q*(κ+κ^2*lo/2) ≤ -Real.log (1-κ*q) ∧
      q*((κ-w)/(1-w*lo)) ≤ Real.log S-Real.log (1-κ*q) := by
  have hq := hl.trans hlq
  have hκ := hw.trans hwκ
  have hmul := mul_le_mul_of_nonneg_right hwκ hq
  have hwu : 0 < 1-w*q := by linarith
  have hwlo : 0 < 1-w*lo := by linarith [mul_le_mul_of_nonneg_left hlq hw]
  constructor
  · have h := log_lower (x := κ*q) ⟨mul_nonneg hκ hq,by linarith⟩
    nlinarith only [h,mul_nonneg (mul_nonneg (sq_nonneg κ) hq) (sub_nonneg.mpr hlq)]
  · have h := log_gap hR hwu
    have hlog := Real.log_le_log hwu hS
    have hnum : 0 ≤ q*(κ-w) := mul_nonneg hq (sub_nonneg.mpr hwκ)
    calc
      _ = (q*(κ-w))/(1-w*lo) := by ring
      _ ≤ (q*(κ-w))/(1-w*q) := div_le_div_of_nonneg_left hnum hwu (by linarith [mul_le_mul_of_nonneg_left hlq hw])
      _ = ((1-w*q)-(1-κ*q))/(1-w*q) := by ring
      _ ≤ _ := by linarith only [h,hlog]

/-- Conversion of lower log estimates to the exponential budget at the
first segment length in the box. The gain is divided by q before q→0. -/
theorem base_comparison {R S q lo P a d e γ : ℝ} {n : ℕ}
    (hR : 0<R) (hS : 0<S) (hl : 0≤lo) (hlo : lo≤q)
    (hP : 1≤P) (hn : P≤(n:ℝ)+1)
    (ha : q*a ≤ -Real.log R) (hd : q*d ≤ Real.log S-Real.log R)
    (he0 : 0≤e) (he : e ≤ (P-1)*a+((n:ℝ)+1-P)*d)
    (hγ : γ ≤ e+e^2*lo/2) :
    R^n*(1+γ*q) ≤ S^((n:ℝ)+1-P) := by
  have hq := hl.trans hlo
  have hlog : e*q ≤ ((n:ℝ)+1-P)*Real.log S-(n:ℝ)*Real.log R := by
    nlinarith only [mul_le_mul_of_nonneg_right he hq,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hP),
      mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hn)]
  have heq := Real.quadratic_le_exp_of_nonneg (mul_nonneg he0 hq)
  have hgain : 1+γ*q ≤ Real.exp (e*q) := by
    nlinarith only [heq,mul_le_mul_of_nonneg_right hγ hq,
      mul_nonneg (mul_nonneg (sq_nonneg e) hq) (sub_nonneg.mpr hlo)]
  have hh := hgain.trans (Real.exp_le_exp.mpr hlog)
  rw [Real.exp_sub,mul_comm _ (Real.log S),mul_comm _ (Real.log R),
    ←Real.rpow_def_of_pos hS,←Real.rpow_def_of_pos hR,Real.rpow_natCast] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos hR n)).mp hh)

def channelShape (u y : ℝ) := (1+y/u)*(1-y+y^2/u)^2

/-- The maximum of the long-channel polynomial on [0,b] occurs at an
endpoint. This finite chord identity avoids a subdivision of the spectrum. -/
theorem shape_endpoints {u b y : ℝ} (hu : 0<u) (hu1 : u≤1)
    (hb : b≤1/2) (hy : y∈Set.Icc 0 b) :
    channelShape u y ≤ max 1 (channelShape u b) := by
  by_cases hb0 : b=0
  · have : y=0 := by linarith [hy.1,hy.2]
    simp [this,channelShape]
  have bp : 0<b := lt_of_le_of_ne (hy.1.trans hy.2) (Ne.symm hb0)
  have hyh : y≤1/2 := hy.2.trans hb
  have hb2 : b^2 ≤ b/2 := by nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr hb)]
  have hy2 : y^2 ≤ y/2 := by nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hyh)]
  have hby : b*y≤b/2 := by linarith only [mul_le_mul_of_nonneg_left hyh bp.le]
  have hsmall : 0 ≤ (2-u)*(b+y)-(b^2+b*y+y^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) (add_nonneg bp.le hy.1),hb2,hy2,hby,hy.1]
  let z := b^3+b^2*y+b*y^2+y^3+u^3+u*((2-u)*(b+y)-(b^2+b*y+y^2))
  have hy0 := hy.1
  have hz : 0≤z := by
    dsimp [z]
    exact add_nonneg (by positivity) (mul_nonneg hu.le hsmall)
  have eid : (b-y)+y*channelShape u b-b*channelShape u y = b*y*(b-y)*z/u^3 := by
    dsimp [z,channelShape]; field_simp; ring
  have hh : 0≤(b-y)+y*channelShape u b-b*channelShape u y := by
    rw [eid]; exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg bp.le hy.1) (sub_nonneg.mpr hy.2)) hz) (pow_nonneg hu.le _)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left 1 (channelShape u b)) (sub_nonneg.mpr hy.2)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 (channelShape u b)) hy.1
  apply (le_of_mul_le_mul_left _ bp)
  nlinarith only [hh,h1,h2]

#print axioms base_comparison
#print axioms shape_endpoints
end
end ChenLin.LongBoxInequalities
