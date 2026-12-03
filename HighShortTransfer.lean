import LongBlockTransfer

/-! First and second powers of a normalized tournament transfer. The second
power has Hilbert--Schmidt norm squared exactly one plus that of the squared
skew part. This avoids a subdivision of the high-variance regime. -/
namespace ChenLin.HighShort
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.ShortGram ChenLin.CenteredEnergy ChenLin.GramSchur
  ChenLin.GramCompression
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def raw (K : Kernel V) : Kernel V := fun i j => K i j-1
def product (A B : Kernel V) : Kernel V := fun i j => avg fun z => A i z*B z j

omit [Nonempty V] in
theorem product_apply (A B : Kernel V) (v : V → ℝ) :
    applyK (product A B) v=applyK A (applyK B v) := by
  funext i; exact GeometricTail.matrix_assoc A B v i

omit [Fintype V] [Nonempty V] in
private theorem raw_skew {K : Kernel V} (hc : ∀ i j,K i j+K j i=2) (i j : V) :
    raw K j i = -raw K i j := by unfold raw; linarith [hc i j]

private theorem raw_row (K : Kernel V) (i : V) : avg (raw K i)=bias K i := by
  change avg (fun j => K i j-1)=_
  rw [avg_sub,avg_const]; rfl

private theorem raw_col {K : Kernel V} (hc : ∀ i j,K i j+K j i=2) (i : V) :
    avg (fun j => raw K j i) = -bias K i := by
  simp_rw [raw_skew hc i]
  simp [avg, Finset.sum_neg_distrib,neg_div,← raw_row]

private theorem raw_mean {K : Kernel V} (hc : ∀ i j,K i j+K j i=2) (v : V → ℝ) :
    avg (applyK (raw K) v) = -pair (bias K) v := by
  unfold applyK
  rw [average_swap (fun i j => raw K i j*v j)]
  simp_rw [avg_right,raw_col hc,neg_mul]
  simp [pair,avg,Finset.sum_neg_distrib,neg_div]

theorem raw_energy {K : Kernel V} (hc : ∀ i j,K i j+K j i=2)
    (hr : ∀ i j,K i j∈Set.Icc 0 2) (v : V → ℝ) : energy (applyK (raw K) v) ≤ a*energy v := by
  let w : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ i, 0≤w i := fun _ => inv_nonneg.mpr hN.le
  have hsum : ∑ i, w i = 1 := by simp [w,hN.ne']
  have hbd (i j : V) : |raw K i j| ≤ 1 := by
    unfold raw; exact abs_le.mpr ⟨by linarith [(hr i j).1],by linarith [(hr i j).2]⟩
  have hn (u : V → ℝ) : SkewNorm.squareNorm w u=energy u := by
    simp only [SkewNorm.squareNorm,energy,pair,avg,w,sq,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have ht : SkewNorm.action w (raw K) v = applyK (raw K) v := by
    funext i; simp only [SkewNorm.action,applyK,w,avg,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  have h := SkewNorm.skew_kernel_square_norm w hw hsum (raw K) (raw_skew hc) hbd v
  rwa [ht,hn,hn,show (2/Real.pi)^2=a by norm_num [a,div_pow]] at h

omit [Nonempty V] in
private theorem sym_skew (A B : Kernel V) (hsy : ∀i j,A j i=A i j)
    (ht : ∀i j,B j i= -B i j) : hs A B = 0 := by
  have swap := average_swap (fun i j => A i j*B i j)
  have he (j : V) : avg (fun i => A i j*B i j) = (-1)*avg (fun i => A j i*B j i) := by
    rw [← avg_scale]
    congr 1; funext i; rw [hsy j i,ht j i]; ring
  simp_rw [he] at swap
  rw [avg_scale] at swap
  unfold ChenLin.CenteredEnergy.hs
  linarith only [swap]

theorem square_hs {K : Kernel V} (hc : ∀ i j,K i j+K j i=2) :
    hs (product K K) (product K K) = 1+hs (product (raw K) (raw K)) (product (raw K) (raw K)) := by
  let A := raw K
  let Z := product A A
  let one : V → ℝ := fun _ => 1
  let d := bias K
  let U := outer d one
  let T := outer one d
  let J := outer one one
  have he (i j z) : K i z*K z j = 1+A i z+A z j+A i z*A z j := by dsimp [A,raw]; ring
  have hk : product K K = (J+Z)+(U-T) := by
    funext i j; simp only [product,he,avg_add,avg_const]
    change 1+avg (raw K i)+avg (fun z => raw K z j)+Z i j= (1*1+Z i j)+(d i*1-1*d j)
    rw [raw_row,raw_col hc]; dsimp [d]; ring
  have hsym (i j : V) : Z j i=Z i j := by
    unfold Z product; congr 1; funext z
    change raw K j z*raw K z i=raw K i z*raw K z j
    rw [raw_skew hc z j,raw_skew hc i z]; ring
  have hcross : hs (J+Z) (U-T)=0 := by
    apply sym_skew
    · intro i j; change 1*1+Z j i=1*1+Z i j; rw [hsym]
    · intro i j; simp [U,T,outer,one]
  have hzz : hs Z J = -degreeVariance K := by
    rw [hs_outer]
    have h1 : applyK A one=d := by funext i; simp [applyK,one,A,raw_row,d]
    change pair one (applyK (product A A) one) = _
    rw [product_apply,h1,one_pair,raw_mean hc]
    exact congrArg Neg.neg (bias_energy K)
  have hdd : pair d d=degreeVariance K := bias_energy K
  have hdo : pair d one=0 := by simp [pair,one,d,bias_mean hc]
  have hod : pair one d=0 := by simp [one_pair,d,bias_mean hc,one]
  have hoo : pair one one=1 := by simp [one,pair]
  rw [hk,hs_sq_add,hcross,hs_sq_add,hs_comm J Z,hzz,hs_sq_sub]
  simp only [J,U,T,outer_outer,hoo,hdo,hod,hdd]
  ring

theorem square_transfer {K : Kernel V} (hc : ∀ i j,K i j+K j i=2)
    (hr : ∀ i j,K i j∈Set.Icc 0 2) (v : V → ℝ) :
    energy (applyK K (applyK K v)) ≤ (1+a)*energy v := by
  let A := raw K
  let Z := product A A
  have hZ : hs Z Z ≤ a*hs A A := by
    unfold hs
    rw [average_swap (fun i j => Z i j*Z i j),average_swap (fun i j => A i j*A i j),← avg_scale]
    exact average_mono fun j => raw_energy hc hr (fun i => A i j)
  have hA : hs A A ≤ 1 := by
    calc
      _ ≤ avg (fun _ : V => avg (fun _ : V => (1:ℝ))) := by
        apply average_mono; intro i; apply average_mono; intro j
        dsimp [A,raw]; nlinarith only [mul_nonneg (hr i j).1 (sub_nonneg.mpr (hr i j).2)]
      _ = 1 := by simp
  have ha : 0≤a := by linarith [a_bounds.1]
  rw [← product_apply]
  apply (apply_hs _ _).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  rw [square_hs hc]
  change 1+hs Z Z≤1+a
  linarith only [hZ,mul_le_mul_of_nonneg_left hA ha]

theorem first_transfer {K : Kernel V} (hc : ∀ i j,K i j+K j i=2)
    (hr : ∀ i j,K i j∈Set.Icc 0 2) (f : V → ℝ) :
    energy (applyK K f) ≤ (17/10)*energy f := by
  let q := degreeVariance K
  let m := avg f
  let u := center f
  let d := bias K
  let af := applyK (raw K) f
  let one : V → ℝ := fun _ => 1
  have hq0 : 0≤q := average_nonneg fun _ => sq_nonneg _
  have hq1 : q≤1/3 := degreeVariance_le_third hr hc
  have hdr : rms d=Real.sqrt q := by change Real.sqrt (energy d)=_; rw [bias_energy]
  have he0 : energy one=1 := by simp [energy,pair,one]
  have hdf : pair d f=pair d u := by
    rw [psymm d f,psymm d u,center_pair _ _ (bias_mean hc)]
  have hab : pair one af = -pair d u := by rw [one_pair,raw_mean hc,hdf]
  have hs : applyK K f = fun i => m*one i+1*af i := by
    funext i
    have h (j : V) : K i j*f j = f j + raw K i j*f j := by unfold raw; ring
    simp [applyK,h,af,m,one]
  have hE := expand_energy m 1 one af
  rw [← hs,he0,hab] at hE
  have ht : -(m*pair d u) ≤ |m| * (Real.sqrt q*rms u) := calc
    _ ≤ |m*pair d u| := neg_le_abs _
    _ = _ := abs_mul .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdr ▸ abs_pair_le d u) (abs_nonneg m)
  have hd : (Real.sqrt q)^2≤(17/10-(1+a))*(17/10-a) := by
    rw [Real.sq_sqrt hq0]
    have h := mul_le_mul (show (0.29:ℝ)≤17/10-(1+a) by linarith [a_bounds.2])
      (show (1.29:ℝ)≤17/10-a by linarith [a_bounds.2]) (by norm_num) (by linarith [a_bounds.2])
    linarith
  have hg := schur (show 1+a<17/10 by linarith [a_bounds.2]) hd |m| (rms u)
  rw [sq_abs,rms_sq] at hg
  have he := raw_energy hc hr f
  change energy af≤a*energy f at he
  have hsp : energy f=m^2+energy u := split_energy f
  rw [hsp] at he ⊢
  nlinarith only [he,hE,hg,ht]

theorem endpoints {K : Kernel V} (hc : ∀ i j,K i j+K j i=2)
    (hr : ∀ i j,K i j∈Set.Icc 0 2) :
    energy (applyK K (fun _ => 1)) ≤ 4/3 ∧
    energy (applyK K (applyK K (fun _ => 1))) ≤ 1 := by
  let q := degreeVariance K
  let d := bias K
  let B := applyK (block K)
  have q0 : 0≤q := average_nonneg fun _ => sq_nonneg _
  have q1 : q≤1/3 := degreeVariance_le_third hr hc
  have hd : avg d=0 := bias_mean hc
  have he : energy d=q := bias_energy K
  have h1 : applyK K (fun _ => 1)=fun i => 1+d i := by funext i; simp [applyK,d,bias]
  have h2 : applyK K (fun i => 1+d i) = fun i => (1-q)+(d i+B d i) := by
    funext i; simpa only [one_mul,show pair (bias K) d=q from he] using step_formula (K:=K) d hd 1 i
  have hz : avg (fun i => d i+B d i)=0 := by rw [avg_add,hd,block_mean hc]; ring
  have h := expand_energy 1 1 d (B d)
  have ho : pair d (B d)=0 := block_quadratic_zero hc _
  simp only [one_mul,one_pow,mul_one,ho,mul_zero,add_zero,he] at h
  have hh := CenteredEnergy.image_variance_bound hc hr d
  change energy (B d) ≤ (1/2-q)*energy d at hh
  rw [he] at hh
  rw [h1,h2,energy_const_add _ _ hd,energy_const_add _ _ hz,he,h]
  constructor <;> nlinarith only [hh,q0,q1]

private theorem rational_floor {S U e : ℝ} (hS : S∈Set.Ioc 0 1) (m n : ℕ) (hn : 0<n)
    (hnum : U^n*S^m≤1) (he : e*(n:ℝ) ≤ -(m:ℝ)) : U≤S^e := by
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hS.1.le _)
  rw [←Real.rpow_natCast (S^e) n,←Real.rpow_mul hS.1.le]
  have hh := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2 he
  rw [Real.rpow_neg hS.1.le,Real.rpow_natCast] at hh
  apply le_trans _ hh
  rw [←one_div]
  exact (le_div_iff₀ (pow_pos hS.1 m)).mpr hnum

omit [Nonempty V] in
private theorem rms_of_energy {u v : V → ℝ} {C e : ℝ}
    (hu : energy v≤C*energy u) (hC : C≤(0.87:ℝ)^(2*e)) :
    rms v≤(0.87:ℝ)^e*rms u := by
  apply le_of_sq_le_sq _ (show 0≤(0.87:ℝ)^e*rms u by
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _))
  rw [mul_pow,rms_sq,rms_sq,←Real.rpow_two,←Real.rpow_mul (by norm_num : (0:ℝ)≤0.87),mul_comm e]
  exact hu.trans (mul_le_mul_of_nonneg_right hC (energy_nonneg _))

omit [Nonempty V] in
private theorem endpoint_of_energy {v : V → ℝ} {C e : ℝ}
    (hu : energy v≤C) (hC : C≤(0.87:ℝ)^(2*e)) : rms v≤(0.87:ℝ)^e := by
  apply le_of_sq_le_sq _ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤0.87) _)
  rw [rms_sq,←Real.rpow_two,←Real.rpow_mul (by norm_num : (0:ℝ)≤0.87),mul_comm e]
  exact hu.trans hC

/-- Both orientations, both short lengths, and the stronger endpoint
estimates at the fixed high-variance rate. -/
theorem high_short {K : Kernel V} (hc : ∀ i j,K i j+K j i=2)
    (hr : ∀ i j,K i j∈Set.Icc 0 2) (b : Bool) (n : ℕ) (hn : n=1 ∨ n=2) :
    (∀ f : V → ℝ, rms (applyWord K (List.replicate n b) f) ≤
      (0.87:ℝ)^((n:ℝ)-P)*rms f) ∧
    rms (rooted K (List.replicate n b)) ≤ (0.87:ℝ)^((n:ℝ)-(P+1)/2) := by
  let T := step K b
  have ht (i j) : T i j+T j i=2 := by cases b <;> exact hc _ _
  have hr' (i j) : T i j∈Set.Icc 0 2 := by cases b <;> exact hr _ _
  have hS : (0.87:ℝ)∈Set.Ioc 0 1 := by constructor <;> norm_num
  have hP := constants.2.2.1
  rw [←apply_one K]
  simp_rw [←LongBlock.switched_word K b]
  rcases hn with rfl|rfl
  · constructor
    · intro f
      apply rms_of_energy (first_transfer ht hr' f)
      exact rational_floor hS 4 1 (by decide) (by norm_num) (by norm_num; linarith)
    · apply endpoint_of_energy (endpoints ht hr').1
      exact rational_floor hS 11 5 (by decide) (by norm_num) (by norm_num; linarith)
  · constructor
    · intro f
      apply rms_of_energy (square_transfer ht hr' f)
      apply (show 1+a≤1.41 by linarith [a_bounds.2]).trans
      exact rational_floor hS 5 2 (by decide) (by norm_num) (by norm_num; linarith)
    · apply endpoint_of_energy (endpoints ht hr').2
      exact rational_floor hS 0 1 (by decide) (by norm_num) (by norm_num; linarith)

#print axioms high_short
#print axioms first_transfer
#print axioms endpoints
#print axioms square_hs
#print axioms square_transfer
end
end ChenLin.HighShort
