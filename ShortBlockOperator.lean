import PurePathRecurrence
import ShortGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The length-one Gram bound on a finite host from its centered spectral bound.
All scalar products are for the uniform measure. -/

namespace ChenLin.ShortBlock
open ChenLin.PurePath ChenLin.SegmentLower ChenLin.FiniteMode ChenLin.ShortGram
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def energy (v : V → ℝ) : ℝ := pair v v

omit [Nonempty V] in
theorem energy_nonneg (v : V → ℝ) : 0 ≤ energy v := average_nonneg fun i => mul_self_nonneg (v i)

omit [Nonempty V] in
theorem rms_sq (v : V → ℝ) : rms v ^ 2 = energy v := Real.sq_sqrt (energy_nonneg v)

theorem cauchy_sq (u v : V → ℝ) : (pair u v)^2 ≤ energy u * energy v := by
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [energy, pair, avg, div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [Nonempty V] in
private theorem psymm (u v : V → ℝ) : pair u v = pair v u := by
  simp only [pair]; simp_rw [mul_comm]

omit [Nonempty V] in
private theorem padd (u v w : V → ℝ) : pair (fun i => u i+v i) w = pair u w+pair v w := by
  simp [pair, add_mul]

omit [Nonempty V] in
private theorem pscale (a : ℝ) (u v : V → ℝ) : pair (fun i => a*u i) v = a*pair u v := by
  simp [pair, mul_assoc]

omit [Nonempty V] in
private theorem expand_energy (a b : ℝ) (u v : V → ℝ) :
    energy (fun i => a*u i+b*v i) = a^2*energy u + 2*a*b*pair u v + b^2*energy v := by
  have hf (i : V) : (a*u i+b*v i)*(a*u i+b*v i) =
      a^2*(u i*u i) + 2*a*b*(u i*v i)+b^2*(v i*v i) := by ring
  unfold energy pair
  simp_rw [hf, avg_add, avg_scale]

private theorem energy_const_add (a : ℝ) (u : V → ℝ) (hu : avg u = 0) :
    energy (fun i => a+u i) = a^2 + energy u := by
  have hf (i : V) : (a+u i)*(a+u i) = a^2 + 2*a*u i + u i*u i := by ring
  simp only [energy,pair]
  simp_rw [hf,avg_add,avg_scale,avg_const,hu,mul_zero,add_zero]

def CenteredBound (K : Kernel V) (A : ℝ) : Prop :=
  ∀ v : V → ℝ, avg v = 0 → energy (applyK (block K) v) ≤ A*energy v

omit [Nonempty V] in
private theorem bias_energy (K : Kernel V) : energy (bias K) = degreeVariance K := by
  simp [energy,pair,bias,degreeVariance,pow_two]

theorem first_block_energy {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hB : CenteredBound K a) (hq : degreeVariance K ∈ Set.Ioc 0 0.23)
    (f : V → ℝ) : energy (applyK K f) ≤ rate (degreeVariance K)^(2*(1-P))*energy f := by
  let m := avg f
  let u := fun i => f i-m
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  let t := pair d u
  have hu : avg u = 0 := by dsimp [u,m]; rw [avg_sub,avg_const,sub_self]
  have hd : avg d = 0 := bias_mean hc
  have hsplit : f = fun i => m+u i := by funext i; dsimp [u]; ring
  have hef : energy f = m^2 + energy u := by conv_lhs => rw [hsplit]; exact energy_const_add m u hu
  have hBu : avg (B u) = 0 := block_mean hc u
  have hvec : applyK K f = fun i => (m-t) + (m*d i + B u i) := by
    conv_lhs => rw [hsplit]
    funext i; exact step_formula u hu m i
  have hzero : avg (fun i => m*d i + B u i) = 0 := by simp [hd,hBu]
  have heK : energy (applyK K f) = (m-t)^2 + m^2*q + 2*m*pair d (B u) + energy (B u) := by
    rw [hvec, energy_const_add _ _ hzero]
    have hx := expand_energy m 1 d (B u)
    simp only [one_mul,one_pow,mul_one] at hx
    rw [hx, bias_energy]
    ring
  have hBn := hB u hu
  change energy (B u) ≤ a*energy u at hBn
  have ht := cauchy_sq d u
  rw [bias_energy] at ht
  change t^2 ≤ q*energy u at ht
  have hBd := hB d hd
  rw [bias_energy] at hBd
  change energy (B d) ≤ a*q at hBd
  have horth : pair d (B d) = 0 := block_quadratic_zero hc d
  let z := fun i => d i + B d i
  have hz : energy z ≤ (1+a)*q := by
    have hx := expand_energy 1 1 d (B d)
    simp only [one_mul,one_pow,mul_one,horth,mul_zero,add_zero] at hx
    have he : energy d = q := bias_energy K
    rw [he] at hx
    change energy z = q+energy (B d) at hx
    linarith
  have hmix := cauchy_sq z u
  have hEu := energy_nonneg u
  have h1 := hmix.trans (mul_le_mul_of_nonneg_right hz hEu)
  let zbound := Real.sqrt ((1+a)*q)
  have ha : 0 ≤ (1+a)*q := mul_nonneg (by linarith [a_bounds.1]) hq.1.le
  have hs : zbound^2 = (1+a)*q := Real.sq_sqrt ha
  have hs0 : 0 ≤ zbound := Real.sqrt_nonneg _
  have hu0 : 0 ≤ rms u := Real.sqrt_nonneg _
  have hsm : |pair z u| ≤ zbound*rms u := by
    have hsq : (zbound*rms u)^2 = ((1+a)*q)*energy u := by rw [mul_pow,hs,rms_sq]
    nlinarith [sq_abs (pair z u), abs_nonneg (pair z u),mul_nonneg hs0 hu0]
  have hmix2 : -(m*pair z u) ≤ |m| * (zbound*rms u) := calc
    _ ≤ |m*pair z u| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsm (abs_nonneg _)
  have hzpair : pair z u = t + pair (B d) u := padd d (B d) u
  have hsk : pair (B d) u = -pair d (B u) := by
    have hh : pair d (B u) = -pair (B d) u := PurePath.block_adjoint hc d u
    linarith only [hh]
  rw [hzpair, hsk] at hmix2
  have hg := gram_one (q:=q) hq hs.le |m| (rms u)
  rw [sq_abs,rms_sq] at hg
  rw [hef,heK]
  apply le_trans _ hg
  nlinarith only [hmix2,ht,hBn]

omit [Nonempty V] in
private theorem paddr (w u v : V → ℝ) : pair w (fun i => u i+v i) = pair w u+pair w v := by
  simp [pair, mul_add]

omit [Nonempty V] in
private theorem pscaler (a : ℝ) (u v : V → ℝ) : pair u (fun i => a*v i) = a*pair u v := by
  simp only [pair, mul_left_comm (u _) a, avg_scale]

def gramVector (K : Kernel V) : V → ℝ :=
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  fun i => (-1)*d i + (1-q)*B d i + B (B d) i + B (B (B d)) i

/-- The Gram mixed vector at t=2 has an exact four-moment norm. Positivity of
energy(a·d+B²d) controls the negative moment coefficient sharply, without
choosing an eigenbasis or introducing a spectral probability measure. -/
theorem mixed_two_energy {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hB : CenteredBound K a) (hq : degreeVariance K ∈ Set.Icc 0 0.23) :
    energy (gramVector K) ≤ degreeVariance K *
      ((1+a)^2+a*(1-degreeVariance K-a)^2) := by
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  let d₁ := B d
  let d₂ := B d₁
  let d₃ := B d₂
  let u := energy d₁
  let v := energy d₂
  let w := energy d₃
  have hdd : pair d d = q := bias_energy K
  have h1 : u ≤ a*q := by
    have hh := hB d (bias_mean hc)
    rwa [bias_energy] at hh
  have h2 : v ≤ a*u := hB d₁ (block_mean hc _)
  have h3 : w ≤ a*v := hB d₂ (block_mean hc _)
  have h01 : pair d d₁ = 0 := block_quadratic_zero hc _
  have h12 : pair d₁ d₂ = 0 := block_quadratic_zero hc _
  have h23 : pair d₂ d₃ = 0 := block_quadratic_zero hc _
  have h02 : pair d d₂ = -u := PurePath.block_adjoint hc d d₁
  have h03 : pair d d₃ = 0 := by
    have hx : pair d d₃ = -pair d₁ d₂ := PurePath.block_adjoint hc d d₂
    rw [hx,h12,neg_zero]
  have h13 : pair d₁ d₃ = -v := PurePath.block_adjoint hc d₁ d₂
  have h10 := (psymm d₁ d).trans h01
  have h20 := (psymm d₂ d).trans h02
  have h30 := (psymm d₃ d).trans h03
  have h21 := (psymm d₂ d₁).trans h12
  have h31 := (psymm d₃ d₁).trans h13
  have h32 := (psymm d₃ d₂).trans h23
  have henergy : energy (gramVector K) =
      q + (2+(1-q)^2)*u + (2*q-1)*v + w := by
    let z := fun i => (-1)*d i + (1-q)*d₁ i + d₂ i + d₃ i
    change pair z z = _
    dsimp only [z]
    simp only [padd,pscale,paddr,pscaler,hdd,h01,h02,h03,h12,h13,h23,h10,h20,h30,h21,h31,h32]
    dsimp only [u,v,w,energy]; ring
  have hl : 2*a*u ≤ a^2*q+v := by
    have hx := expand_energy a 1 d d₂
    rw [h02,show energy d=q from hdd] at hx
    have hz := energy_nonneg (fun i => a*d i+1*d₂ i)
    rw [hx] at hz
    change 0 ≤ a^2*q+2*a*1*(-u)+1^2*v at hz
    linarith
  let e₁ := a*q-u
  let e₂ := a*u-v
  let e₃ := a*v-w
  have he₁ : 0 ≤ e₁ := sub_nonneg.mpr h1
  have he₂ : 0 ≤ e₂ := sub_nonneg.mpr h2
  have he₃ : 0 ≤ e₃ := sub_nonneg.mpr h3
  have hdiff : 0 ≤ a*e₁-e₂ := by dsimp [e₁,e₂]; linarith only [hl]
  have hn : 0 ≤ 1-2*q := by change 0≤1-2*degreeVariance K; linarith [hq.2]
  have ha := a_bounds
  have ha0 : 0 ≤ a := by linarith
  have hq0 : 0≤q := hq.1
  have hcoef : 0 ≤ 2+(1-q)^2+2*a*(2*q-1) := by
    nlinarith only [ha.2,sq_nonneg (1-q),mul_nonneg ha0 hq0]
  have p1 := mul_nonneg hcoef he₁
  have p2 := mul_nonneg hn hdiff
  have p3 := mul_nonneg (sq_nonneg a) he₁
  have p4 := mul_nonneg ha0 he₂
  rw [henergy]
  change _ ≤ q*((1+a)^2+a*(1-q-a)^2)
  dsimp [e₁,e₂,e₃] at p1 p2 p3 p4 he₃
  linarith only [p1,p2,p3,p4,he₃]

private theorem split_pair (r s : ℝ) (v u : V → ℝ) (hv : avg v=0) (hu : avg u=0) :
    pair (fun i => r+v i) (fun i => s+u i) = r*s+pair v u := by
  have hx (i : V) : (r+v i)*(s+u i) = r*s+r*u i+s*v i+v i*u i := by ring
  unfold pair
  simp_rw [hx,avg_add,avg_scale,avg_const,hv,hu,mul_zero,add_zero]

omit [Nonempty V] in
private theorem ksplit (K : Kernel V) (r : ℝ) (u v : V → ℝ) :
    applyK K (fun j => r*u j+v j) = fun i => r*applyK K u i+applyK K v i := by
  funext i
  simp [applyK, mul_add, mul_left_comm (K i _) r]

private theorem abs_pair_le (u v : V → ℝ) : |pair u v| ≤ rms u * rms v := by
  have h := cauchy_sq u v
  have he : (rms u*rms v)^2 = energy u*energy v := by rw [mul_pow,rms_sq,rms_sq]
  exact abs_le_of_sq_le_sq (by rwa [he]) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem rms_linear (s : ℝ) (u v : V → ℝ) :
    rms (fun i => s*u i+v i) ≤ |s| * rms u+rms v := by
  have hx := expand_energy s 1 u v
  simp only [one_mul,one_pow,mul_one] at hx
  have hcross : s*pair u v ≤ |s| * (rms u*rms v) := calc
    _ ≤ |s*pair u v| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_pair_le _ _) (abs_nonneg _)
  let lhs := rms (fun i => s*u i + v i)
  have hl : lhs^2 = s^2*energy u + 2*s*pair u v + energy v := (rms_sq _).trans hx
  have hu : 0 ≤ rms u := Real.sqrt_nonneg _
  have hv : 0 ≤ rms v := Real.sqrt_nonneg _
  have hr : 0 ≤ |s| * rms u + rms v := by positivity
  have hsq : lhs^2 ≤ (|s| * rms u + rms v)^2 := by
    rw [hl,add_sq,mul_pow,sq_abs,rms_sq,rms_sq]
    linarith only [hcross]
  change lhs ≤ _
  exact le_of_sq_le_sq hsq hr

private theorem square_center {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hB : CenteredBound K a) (u : V → ℝ) (hu : avg u = 0) :
    let q := degreeVariance K
    energy (applyK K (applyK K u)) ≤ ((a+q)^2+q*(1+a))*energy u := by
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  let t := pair d u
  let l := -t-pair d (B u)
  let v := fun i => -t*d i+B (B u) i
  have hBu : avg (B u)=0 := block_mean hc u
  have hd : avg d=0 := bias_mean hc
  have hv : avg v=0 := by
    dsimp [v]; rw [avg_add,avg_scale,hd,block_mean hc]; ring
  have hstep : applyK K u = fun i => -t+B u i := by
    funext i
    simpa [t,d,B] using step_formula (K:=K) u hu 0 i
  have hact : applyK K (applyK K u) = fun i => l+v i := by
    rw [hstep]
    funext i
    exact step_formula (B u) hBu (-t) i
  have hB1 := hB u hu
  have hB2 := hB (B u) hBu
  have h0 : 0 ≤ a := by linarith [a_bounds.1]
  have hpow : energy (B (B u)) ≤ a^2*energy u := by
    change energy (B (B u)) ≤ a*energy (B u) at hB2
    change energy (B u) ≤ a*energy u at hB1
    nlinarith only [hB2,mul_le_mul_of_nonneg_left hB1 h0]
  have hur : 0 ≤ rms u := Real.sqrt_nonneg _
  have hdr : 0 ≤ rms d := Real.sqrt_nonneg _
  have htr : |t| * rms d ≤ q*rms u := by
    have hx := mul_le_mul_of_nonneg_right (abs_pair_le d u) hdr
    have he : rms d ^2 = q := (rms_sq _).trans (bias_energy K)
    nlinarith only [hx,congrArg (fun z : ℝ => z*rms u) he]
  have hbr : rms (B (B u)) ≤ a*rms u := by
    have he : (a*rms u)^2 = a^2*energy u := by rw [mul_pow,rms_sq]
    exact le_of_sq_le_sq (by rw [he,rms_sq]; exact hpow) (mul_nonneg h0 hur)
  have hvr : rms v ≤ (a+q)*rms u := by
    have hx := rms_linear (-t) d (B (B u)); rw [abs_neg] at hx
    change rms v ≤ |t| * rms d + rms (B (B u)) at hx
    linarith only [hx,htr,hbr]
  have hq0 : 0≤q := (energy_nonneg (bias K)).trans_eq (bias_energy K)
  have he_v : energy v ≤ (a+q)^2*energy u := by
    calc
      _ = rms v ^ 2 := (rms_sq v).symm
      _ ≤ ((a+q)*rms u)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvr 2
      _ = _ := by rw [mul_pow,rms_sq]
  have had : pair d (B u) = -pair (B d) u := PurePath.block_adjoint hc d u
  let z := fun i => (-1:ℝ)*d i + B d i
  have hl : l = pair z u := by
    change -pair d u-pair d (B u) = pair (fun i => -1*d i+B d i) u
    rw [padd, pscale, had]; ring
  have hz : energy z ≤ q*(1+a) := by
    have he := expand_energy (-1) 1 d (B d)
    have horth : pair d (B d) = 0 := block_quadratic_zero hc d
    have hdd : energy d=q := bias_energy K
    have hbd : energy (B d) ≤ a*energy d := hB d hd
    norm_num only [one_mul,one_pow,mul_one,horth,mul_zero,add_zero,neg_one_sq] at he
    change energy z = energy d + energy (B d) at he
    nlinarith only [he,hdd,hbd,congrArg (fun y : ℝ => a*y) hdd]
  have hl2 : l^2 ≤ q*(1+a)*energy u := by
    rw [hl]
    exact (cauchy_sq z u).trans (mul_le_mul_of_nonneg_right hz (energy_nonneg _))
  change energy (applyK K (applyK K u)) ≤ ((a+q)^2+q*(1+a))*energy u
  rw [hact,energy_const_add _ _ hv]
  linarith only [hl2, he_v]

private theorem bilinear_two {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (u : V → ℝ) (hu : avg u = 0) :
    pair (applyK K (applyK K (fun _ => 1))) (applyK K (applyK K u)) =
      pair (gramVector K) u := by
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  let t := pair d u
  have hdd : pair d d = q := bias_energy K
  have hd : avg d=0 := bias_mean hc
  have hBu : avg (B u)=0 := block_mean hc u
  have h1 (i : V) : applyK K (fun _ => 1) i = 1+d i := by simp [applyK,d,bias]
  have h11 : applyK K (applyK K (fun _ => 1)) = fun i => (1-q)+(d i+B d i) := by
    rw [funext h1]
    funext i; rw [← hdd]; simpa only [one_mul] using step_formula (K:=K) d hd 1 i
  have hstep : applyK K u = fun i => -t+B u i := by
    funext i
    simpa [t,d,B] using step_formula (K:=K) u hu 0 i
  have h2 : applyK K (applyK K u) =
      fun i => (-t-pair d (B u)) + (-t*d i+B (B u) i) := by
    rw [hstep]; funext i; exact step_formula (B u) hBu (-t) i
  have hz1 : avg (fun i => d i+B d i) = 0 := by rw [avg_add,hd,block_mean hc]; ring
  have hz2 : avg (fun i => -t*d i+B (B u) i) = 0 := by rw [avg_add,avg_scale,hd,block_mean hc]; ring
  have hdu : pair d (B u) = -pair (B d) u := PurePath.block_adjoint hc d u
  have hd2 (v : V → ℝ) : pair v (B (B u)) = pair (B (B v)) u := by
    have hA : pair v (B (B u)) = -pair (B v) (B u) := PurePath.block_adjoint hc v (B u)
    have hB : pair (B v) (B u) = -pair (B (B v)) u := PurePath.block_adjoint hc (B v) u
    rw [hA,hB,neg_neg]
  have hort : pair (B d) d = 0 := (psymm _ _).trans (block_quadratic_zero hc d)
  rw [h11,h2,split_pair _ _ _ _ hz1 hz2]
  change _ = pair (fun i => (-1)*d i+(1-q)*B d i+B (B d) i+B (B (B d)) i) u
  have Badd (p r : V → ℝ) : B (fun i => p i+r i) = fun i => B p i+B r i := by
    funext i; simp [B,applyK,mul_add]
  simp only [padd,paddr,pscale,pscaler,hd2,Badd,hdu,hort,hdd,t]
  ring

theorem second_block_energy {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hB : CenteredBound K a) (hq : degreeVariance K ∈ Set.Ioc 0 0.23)
    (f : V → ℝ) : energy (applyK K (applyK K f)) ≤
      rate (degreeVariance K)^(2*(2-P))*energy f := by
  let d := bias K
  let B := applyK (block K)
  let q := degreeVariance K
  let m := avg f
  let u := fun i => f i-m
  let T := fun v => applyK K (applyK K v)
  let e := energy (B d)
  have hu : avg u = 0 := by dsimp [u,m]; rw [avg_sub,avg_const,sub_self]
  have hd : avg d = 0 := bias_mean hc
  have hdd : pair d d = q := bias_energy K
  have hq' : 0 < q := hq.1
  have hB1 : e ≤ a*q := by simpa only [bias_energy] using hB (bias K) hd
  let μ := e/q
  have hμ : μ ≤ a := (div_le_iff₀ hq').2 hB1
  have hμq : μ*q=e := div_mul_cancel₀ _ hq'.ne'
  let one : V → ℝ := fun _ => 1
  have h1 (i : V) : applyK K one i = 1+d i := by simp [one,applyK,d,bias]
  have h11 : T one = fun i => (1-q)+(d i+B d i) := by
    dsimp only [T]
    rw [funext h1]; funext i; rw [← hdd]; simpa only [one_mul] using step_formula (K:=K) d hd 1 i
  have hnorm : energy (T one) = 1-(1-μ)*q+q^2 := by
    have hz : avg (fun i => d i+B d i) = 0 := by rw [avg_add,hd,block_mean hc]; ring
    have he := expand_energy 1 1 d (B d)
    have ho : pair d (B d) = 0 := block_quadratic_zero hc d
    simp only [one_mul,one_pow,mul_one,ho,mul_zero,add_zero] at he
    rw [h11,energy_const_add _ _ hz,he,show energy d=q from hdd]
    change (1-q)^2+(q+e) = _
    linarith only [hμq]
  have hs : f = fun i => m*one i + u i := by funext i; simp [one,u]
  have hT : T f = fun i => m*(T one i)+T u i := by
    dsimp only [T]
    conv_lhs => rw [hs,ksplit,ksplit]
  have hg := mixed_two_energy hc hB ⟨hq.1.le,hq.2⟩
  let bound := Real.sqrt (q*((1+a)^2+a*(1-q-a)^2))
  have ha : 0 ≤ a := by linarith [a_bounds.1]
  have hs0 : bound^2=q*((1+a)^2+a*(1-q-a)^2) := Real.sq_sqrt (by positivity)
  have hgv : rms (gramVector K) ≤ bound := by
    have hh := rms_sq (gramVector K)
    change energy _ ≤ q*((1+a)^2+a*(1-q-a)^2) at hg
    exact le_of_sq_le_sq (by rw [hh,hs0]; exact hg) (Real.sqrt_nonneg _)
  have hp := (abs_pair_le (gramVector K) u).trans (mul_le_mul_of_nonneg_right hgv
    (Real.sqrt_nonneg _ : 0≤rms u))
  have hcross : m*pair (T one) (T u) ≤ |m| * (bound*rms u) := by
    rw [show pair (T one) (T u) = pair (gramVector K) u from bilinear_two hc u hu]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  have hu2 := square_center hc hB u hu
  change energy (T u) ≤ ((a+q)^2+q*(1+a))*energy u at hu2
  have hgr := gram_two hq hμ hs0.le |m| (rms u)
  rw [sq_abs,rms_sq] at hgr
  have hfin := expand_energy m 1 (T one) (T u)
  simp only [one_mul,one_pow,mul_one,hnorm] at hfin
  have hef : energy f = m^2+energy u := by
    have hff : f = fun i => m+u i := by funext i; dsimp [u]; ring
    conv_lhs => rw [hff]
    exact energy_const_add m u hu
  change energy (T f) ≤ _
  rw [hT,hfin,hef]
  apply le_trans _ hgr
  linarith only [hcross,hu2]

private theorem transpose_bias {K : Kernel V} (hc : ∀ i j, K i j+K j i=2) (i : V) :
    bias (fun x y => K y x) i = -bias K i := by
  have hh : avg (fun j => K i j + K j i) = 2 := by simp_rw [hc]; simp
  rw [avg_add] at hh
  change avg (fun j => K j i)-1 = -(avg (K i)-1)
  linarith

private theorem transpose_variance {K : Kernel V} (hc : ∀ i j, K i j+K j i=2) :
    degreeVariance (fun x y => K y x) = degreeVariance K := by
  change avg (fun i => (bias (fun x y => K y x) i)^2) = avg (fun i => (bias K i)^2)
  simp_rw [transpose_bias hc, neg_sq]

private theorem transpose_bound {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hB : CenteredBound K a) : CenteredBound (fun x y => K y x) a := by
  intro v hv
  have hs (i j : V) : block (fun x y => K y x) i j = -block K i j := by
    simp only [block,transpose_bias hc]
    linarith [hc i j]
  have hEq (i : V) : applyK (block (fun x y => K y x)) v i = -applyK (block K) v i := by
    simp [applyK,hs,avg, Finset.sum_neg_distrib, neg_div]
  have he : energy (applyK (block (fun x y => K y x)) v) = energy (applyK (block K) v) := by
    unfold energy pair
    simp_rw [hEq,neg_mul_neg]
  rw [he]
  exact hB v hv

private theorem rate_pos {q : ℝ} (hq : q ∈ Set.Icc 0 0.23) : 0 < rate q := by
  dsimp [rate]
  nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr constants.2.1.le),sq_nonneg q,hq.2]

/-- Both short blocks, ready to insert into the uniform segment estimate. -/
theorem short_segments {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hB : CenteredBound K a) (hq : degreeVariance K ∈ Set.Ioc 0 0.23)
    (b : Bool) (n : ℕ) (hn : n=1 ∨ n=2) (f : V → ℝ) :
    rms (applyWord K (List.replicate n b) f) ≤
      rate (degreeVariance K)^((n:ℝ)-P)*rms f := by
  let L := FiniteHost.step K b
  have hcomp : ∀ i j, L i j+L j i=2 := by
    intro i j; cases b <;> exact hc _ _
  have hv : degreeVariance L = degreeVariance K := by
    cases b
    · exact transpose_variance hc
    · rfl
  have hL : CenteredBound L a := by
    cases b
    · exact transpose_bound hc hB
    · exact hB
  have hLq : degreeVariance L ∈ Set.Ioc 0 0.23 := by rwa [hv]
  have hE : energy (applyWord K (List.replicate n b) f) ≤
      rate (degreeVariance K)^(2*((n:ℝ)-P))*energy f := by
    rcases hn with rfl | rfl
    · have hh : applyWord K (List.replicate 1 b) f = applyK L f := by rfl
      rw [hh]; simpa only [hv,Nat.cast_one] using first_block_energy (K:=L) hcomp hL hLq f
    · have hh : applyWord K (List.replicate 2 b) f = applyK L (applyK L f) := by rfl
      rw [hh]; simpa only [hv,Nat.cast_ofNat] using second_block_energy (K:=L) hcomp hL hLq f
  let S := rate (degreeVariance K)
  have hS : 0 < S := rate_pos ⟨hq.1.le,hq.2⟩
  have hr : 0 ≤ S^((n:ℝ)-P)*rms f := mul_nonneg (Real.rpow_nonneg hS.le _) (Real.sqrt_nonneg _)
  have hpow : (S^((n:ℝ)-P))^2 = S^(2*((n:ℝ)-P)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hS.le]
    congr 1; ring
  apply le_of_sq_le_sq _ hr
  rw [mul_pow,hpow,rms_sq,rms_sq]
  exact hE

#print axioms short_segments
#print axioms second_block_energy
#print axioms mixed_two_energy
#print axioms first_block_energy
end
end ChenLin.ShortBlock




