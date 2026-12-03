import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Scalar Schur estimates for directed blocks of lengths one and two.
The lower bound on the inverse power uses an elementary exponential inequality
and the first three terms of (1-x)⁻². The quadratic coefficient 7/5 suffices. -/

namespace ChenLin.ShortGram
noncomputable section

def a : ℝ := 4/Real.pi^2
def P : ℝ := 2/(1-a)
def c : ℝ := 1/(1+a)
def rate (q : ℝ) : ℝ := 1-c*q+q^2/5

theorem a_bounds : 0.40528 < a ∧ a < 0.40529 := by
  unfold a
  have h := Real.pi_gt_d6
  have h' := Real.pi_lt_d6
  constructor
  · apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [mul_self_lt_mul_self (by positivity : (0:ℝ) ≤ Real.pi) h']
  · apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3.141592) h]

theorem constants : 0.711 < c ∧ c < 0.712 ∧ 3.36 < P ∧ P < 3.365 := by
  obtain ⟨h,h'⟩ := a_bounds
  have hp : 0 < 1+a := by linarith
  have hm : 0 < 1-a := by linarith
  unfold c P
  constructor
  · apply (lt_div_iff₀ hp).2; linarith
  constructor
  · apply (div_lt_iff₀ hp).2; linarith
  constructor
  · apply (lt_div_iff₀ hm).2; linarith
  · apply (div_lt_iff₀ hm).2; linarith

private theorem inverse_linear {x e : ℝ} (hx : x < 1) (he : 0 ≤ e) :
    1+e*x ≤ (1-x)^(-e) := by
  have h := Real.log_le_sub_one_of_pos (x := 1-x) (by linarith)
  rw [Real.rpow_def_of_pos (by linarith)]
  calc
    _ ≤ Real.exp (e*x) := by linarith [Real.add_one_le_exp (e*x)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg he (show 0 ≤ -x-Real.log (1-x) by linarith)])

private theorem inverse_quadratic {x e : ℝ} (hx : x ∈ Set.Ico 0 1) (he : 2 ≤ e) :
    1+e*x+(2*e-1)*x^2 ≤ (1-x)^(-e) := by
  have hy : 0 < 1-x := sub_pos.mpr hx.2
  have hp : 1+2*x+3*x^2 ≤ (1-x)^(-(2:ℝ)) := by
    rw [Real.rpow_neg hy.le, Real.rpow_two, ← one_div, le_div_iff₀ (sq_pos_of_pos hy)]
    nlinarith only [mul_nonneg (pow_nonneg hx.1 3) (show 0 ≤ 4-3*x by linarith [hx.2])]
  have hr := inverse_linear (e:=e-2) hx.2 (by linarith)
  rw [show -e = -(2:ℝ) + -(e-2) by ring, Real.rpow_add hy]
  calc
    _ ≤ (1+2*x+3*x^2)*(1+(e-2)*x) := by
      nlinarith only [mul_nonneg (show 0 ≤ e-2 by linarith) (pow_nonneg hx.1 3)]
    _ ≤ _ := mul_le_mul hp hr (by nlinarith [mul_nonneg (sub_nonneg.mpr he) hx.1])
      (Real.rpow_nonneg hy.le _)

/-- Common bound, valid for the exponents E=2(P-t) at t=1,2. -/
theorem rate_power_lower {q e : ℝ} (hq : q ∈ Set.Icc 0 0.23)
    (he : 2.72 ≤ e) :
    1+e*c*q + (7/5)*q^2 ≤ (rate q)^(-e) := by
  obtain ⟨hc,hc',_,_⟩ := constants
  let x := c*q-q^2/5
  have hlo : 0.665*q ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2), mul_nonneg hq.1 (sub_nonneg.mpr hc.le)]
  have hhi : x < 1 := by
    dsimp [x]
    nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hc'.le), sq_nonneg q, hq.2]
  have hp := inverse_quadratic (x:=x) (e:=e) ⟨by linarith [hq.1],hhi⟩ (by linarith)
  have hxs := mul_self_le_mul_self (show 0 ≤ 0.665*q by linarith [hq.1]) hlo
  have hm := mul_le_mul_of_nonneg_left hxs (show 0 ≤ 2*e-1 by linarith)
  have hb : 7/5 ≤ (2*e-1)*0.665^2-e/5 := by linarith
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg q)
  have hr : 1-x = rate q := by dsimp [x,rate]; ring
  rw [← hr]
  apply le_trans _ hp
  change _ ≤ 1+e*x+(2*e-1)*x^2
  dsimp [x] at hm ⊢
  nlinarith only [hm,h]

/-- The two-coordinate Schur test, directly in quadratic-form language. -/
theorem schur {A D B X : ℝ} (hA : A < X) (hdet : B^2 ≤ (X-A)*(X-D)) (x y : ℝ) :
    A*x^2+2*B*x*y+D*y^2 ≤ X*(x^2+y^2) := by
  have hh := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)
  have ha : 0 < X-A := sub_pos.mpr hA
  by_contra! hn
  nlinarith only [mul_pos ha (sub_pos.mpr hn), sq_nonneg ((X-A)*x-B*y), hh]

private theorem slope_one : (2*(P-1))*c = P := by
  have hp : 0 < 1+a := by linarith [a_bounds.1]
  have hm : 0 < 1-a := by linarith [a_bounds.2]
  unfold P c
  field_simp; ring

/-- Sharp Gram estimate for t=1. The inputs are an upper bound on the
constant and centered diagonal blocks and a square bound on their mixed term. -/
theorem gram_one {q B : ℝ} (hq : q ∈ Set.Ioc 0 0.23) (hB : B^2 ≤ (1+a)*q) (x y : ℝ) :
    (1+q)*x^2+2*B*x*y+(a+q)*y^2 ≤ rate q ^ (2*(1-P)) * (x^2+y^2) := by
  have hP := constants.2.2.1
  have ha := a_bounds
  let X := 1+P*q
  have hX : 1+q < X := by dsimp [X]; nlinarith [mul_pos (show 0 < P-1 by linarith) hq.1]
  have hid : (P-1)*(1-a) = 1+a := by
    unfold P
    field_simp [show 1-a ≠ 0 by linarith [ha.2]]; ring
  have hdet : B^2 ≤ (X-(1+q))*(X-(a+q)) := by
    dsimp [X]
    nlinarith only [hB, congrArg (fun z : ℝ => z*q) hid, sq_nonneg ((P-1)*q)]
  have hh := schur hX hdet x y
  have hr := rate_power_lower (e:=2*(P-1)) ⟨hq.1.le,hq.2⟩ (by linarith)
  rw [slope_one, show -(2*(P-1)) = 2*(1-P) by ring] at hr
  exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [X]; nlinarith [sq_nonneg q]) (by positivity))

def A₂ : ℝ := 4*a/(1-a^2)

private theorem slope_two : (2*(P-2))*c = A₂ := by
  have ha := a_bounds
  unfold P c A₂
  have h1 : 1-a ≠ 0 := by linarith [ha.2]
  have h2 : 1+a ≠ 0 := by linarith [ha.1]
  rw [show 1-a^2 = (1-a)*(1+a) by ring]; field_simp; ring

private theorem A₂_bounds : 1.939 < A₂ ∧ A₂ < 1.941 := by
  have ha := a_bounds
  have hs₁ := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 0.40528) ha.1
  have hs₂ := mul_self_lt_mul_self (by linarith [ha.1] : (0:ℝ) ≤ a) ha.2
  have hp : 0 < 1-a^2 := by nlinarith
  unfold A₂
  constructor
  · apply (lt_div_iff₀ hp).2; nlinarith
  · apply (div_lt_iff₀ hp).2; nlinarith

private theorem endpoint_poly {q y : ℝ} (hq : q ∈ Set.Icc 0 0.23) (hy : y ∈ Set.Icc 0 a) :
    (1+y)^2+y*(1-q-y)^2 ≤ (1+a)^2+a*(1-q-a)^2 := by
  have ha := a_bounds
  have h1 : 0 ≤ 1-q-y := by linarith [hq.2,hy.2,ha.2]
  have h2 : 0 ≤ 1-q-a := by linarith [hq.2,ha.2]
  have hp : 0 ≤ 1+a+y + (1-q-a)^2 - y*((1-q-y)+(1-q-a)) := by
    nlinarith [sq_nonneg (1-q-a),mul_nonneg hy.1 hq.1, sq_nonneg y, mul_nonneg hy.1 (by linarith [ha.1] : 0≤a),
      ha.1,hy.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) hp, sub_nonneg.mpr hy.2]

theorem gram_two {q μ B : ℝ} (hq : q ∈ Set.Ioc 0 0.23) (hμ : μ ≤ a)
    (hB : B^2 ≤ q*((1+a)^2+a*(1-q-a)^2)) (x y : ℝ) :
    (1-(1-μ)*q+q^2)*x^2 + 2*B*x*y + ((a+q)^2+q*(1+a))*y^2 ≤
      rate q ^ (2*(2-P)) * (x^2+y^2) := by
  let X := 1+A₂*q+(7/5)*q^2
  let t := A₂+1-a
  let b : ℝ := 2/5
  let u := 1-a^2
  let v := A₂-1-3*a
  have ha := a_bounds
  have hA := A₂_bounds
  have hs₂ := mul_self_lt_mul_self (by linarith [ha.1] : (0:ℝ) ≤ a) ha.2
  have ht : 0 < t := by dsimp [t]; linarith [hA.1,ha.2]
  have ht' : t ≤ 2.55 := by dsimp [t]; linarith [hA.2,ha.1]
  have hv : -0.28 ≤ v := by dsimp [v]; linarith [hA.1,ha.2]
  have hu : 0.83 ≤ u := by dsimp [u]; nlinarith
  have ht0 : t*u = (1+a)^2+a*(1-a)^2 := by
    dsimp [t,u,A₂]
    field_simp [show 1-a^2 ≠ 0 by dsimp [u] at hu; linarith]; ring
  have hc1 : 0 ≤ t*v+b*u+2*a*(1-a) := by
    dsimp [b]
    nlinarith [mul_nonneg ht.le (show 0≤v+0.28 by linarith), ha.1, hs₂]
  have hc2 : 0 ≤ b*(t+v)-a := by dsimp [b,t,v]; linarith [hA.1,ha.2]
  have hpoly : (1+a)^2+a*(1-q-a)^2 ≤ (t+b*q)*(u+v*q+b*q^2) := by
    nlinarith only [ht0, mul_nonneg hc1 hq.1.le, mul_nonneg hc2 (sq_nonneg q),
      mul_nonneg (sq_nonneg b) (pow_nonneg hq.1.le 3)]
  have hX : 1-(1-a)*q+q^2 < X := by
    have hh := mul_pos hq.1 (by dsimp [b]; nlinarith [hq.1] : 0 < t+b*q)
    dsimp [t,b] at hh; dsimp [X]; nlinarith
  have hd : B^2 ≤ (X-(1-(1-a)*q+q^2))*(X-((a+q)^2+q*(1+a))) := by
    have h := hB.trans (mul_le_mul_of_nonneg_left hpoly hq.1.le)
    dsimp [t,b,u,v] at h; dsimp [X]; linarith only [h]
  have hh := schur hX hd x y
  have hr := rate_power_lower (e:=2*(P-2)) ⟨hq.1.le,hq.2⟩ (by linarith [constants.2.2.1])
  rw [slope_two, show -(2*(P-2)) = 2*(2-P) by ring] at hr
  have hh' := mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ) hq.1.le) (sq_nonneg x)
  calc
    _ ≤ (1-(1-a)*q+q^2)*x^2+2*B*x*y+((a+q)^2+q*(1+a))*y^2 := by nlinarith only [hh']
    _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_right hr (by positivity))

#print axioms gram_one
#print axioms gram_two
end
end ChenLin.ShortGram

