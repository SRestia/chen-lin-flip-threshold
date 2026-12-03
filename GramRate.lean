import GramTraceTest

/-! Polynomial lower approximation to the target squared norm. Only a cubic
inequality is needed for the fractional exponent; all evaluated quantities
in the certificate are rational. -/
namespace ChenLin.GramRate
open ChenLin.ShortGram ChenLin.DyadicBox

noncomputable def base (high : Bool) (q : ℝ) := if high then (0.87:ℝ) else 1-0.712*q+q^2/5
noncomputable def target (high : Bool) (q : ℝ) := if high then (0.87:ℝ) else rate q
def poly (r : ℝ) (t : ℕ) := r^(2*t-7)*(1-0.36*(1-r))

theorem cubic_root {r : ℝ} (hr : r∈Set.Icc 0.8 1) :
    1-0.36*(1-r) ≤ r^((1:ℝ)/3) := by
  let x := 1-r
  have hx0 : 0≤x := sub_nonneg.mpr hr.2
  have hx1 : x≤1/5 := by dsimp [x];linarith [hr.1]
  have h : 0≤0.08-0.3888*x := by linarith only [hx1]
  have hc : (1-0.36*x)^3≤1-x := by
    nlinarith only [mul_nonneg hx0 h,pow_nonneg hx0 3]
  have hr0 : 0≤r := by linarith [hr.1]
  have hroot : (r^((1:ℝ)/3))^3=r := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hr0]
    norm_num
  by_contra! hn
  have hlt := pow_lt_pow_left₀ hn (Real.rpow_nonneg hr0 _) (by decide : 3≠0)
  rw [hroot] at hlt
  change r<(1-0.36*x)^3 at hlt
  dsimp [x] at hc hlt; linarith

theorem poly_le {r S : ℝ} (hr : r∈Set.Icc 0.8 1) (hS : r≤S) (hS1 : S≤1)
    (t : ℕ) (ht : 4≤t) : poly r t ≤ S^(2*((t:ℝ)-P)) := by
  have hp := constants
  have rr : 0<r := by linarith [hr.1]
  have hS0 : 0<S := rr.trans_le hS
  have ht' : (4:ℝ)≤t := by exact_mod_cast ht
  have he : 0≤2*((t:ℝ)-10/3) := by linarith
  have hpow : ((2*t-7:ℕ):ℝ)+1/3=2*((t:ℝ)-10/3) := by
    rw [Nat.cast_sub (by omega : 7≤2*t)]; push_cast; ring
  calc
    _ ≤ r^(2*t-7)*r^((1:ℝ)/3) := mul_le_mul_of_nonneg_left (cubic_root hr) (pow_nonneg rr.le _)
    _ = r^(2*((t:ℝ)-10/3)) := by rw [←Real.rpow_natCast,←Real.rpow_add rr,hpow]
    _ ≤ S^(2*((t:ℝ)-10/3)) := Real.rpow_le_rpow rr.le hS he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hS0 hS1 (by linarith only [hp.2.2.1])

theorem target_bound (high : Bool) {q : ℝ} (hq : q∈Set.Icc 0 (1/3:ℝ))
    (hlo : high=false → q≤0.23) (t : ℕ) (ht : 4≤t) :
    poly (base high q) t≤target high q^(2*((t:ℝ)-P)) := by
  cases high with
  | true => exact poly_le (by norm_num [base]) (by norm_num [base,target]) (by norm_num [target]) t ht
  | false =>
    have h := hlo rfl
    have hp := constants
    have hq0 := hq.1
    have hq2 : q^2≤0.23*q := by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr h)]
    apply poly_le _ _ _ t ht
    · constructor <;> dsimp [base] <;> nlinarith only [h,hq0,hq2,sq_nonneg q]
    · dsimp [base,target,rate]; nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hp.2.1.le)]
    · dsimp [target,rate]; nlinarith only [hq2,mul_nonneg hq0 (sub_nonneg.mpr hp.1.le)]

def pointI (q : ℚ) := rational q q
def baseI (high : Bool) (Q : I) :=
  if high then pointI (87/100) else 1-pointI (712/1000)*Q+pointI (1/5)*square Q
def polyI (R : I) (t : ℕ) := R^(2*t-7)*(1-pointI (9/25)*(1-R))

theorem point_has (r : ℚ) : (pointI r).Has r := rational_has ⟨le_rfl,le_rfl⟩
theorem base_has (high : Bool) {Q : I} {q : ℝ} (hQ : Q.Has q) :
    (baseI high Q).Has (base high q) := by
  cases high
  · have h := add_has (sub_has one_has (mul_has (point_has (712/1000)) hQ)) (mul_has (point_has (1/5)) (square_has hQ))
    convert h using 1 <;> norm_num [base,baseI,div_eq_mul_inv,mul_comm]
  · convert point_has (87/100) using 1 <;> norm_num [base,baseI]
theorem poly_has {R : I} {r : ℝ} (hr : R.Has r) (t : ℕ) : (polyI R t).Has (poly r t) := by
  have h := mul_has (pow_has hr (2*t-7)) (sub_has one_has (mul_has (point_has (9/25)) (sub_has one_has hr)))
  convert h using 1 <;> norm_num [polyI,poly]

#print axioms target_bound
end ChenLin.GramRate


