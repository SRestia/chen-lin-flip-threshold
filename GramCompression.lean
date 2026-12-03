import GramSchur
import HighVarianceTail

/-! The centered compression of a transfer power is a power of the skew block
plus a finite sum of rank-one kernels. The vectors in both factors of each
summand are evaluated by the previously verified moment recurrence. -/

namespace ChenLin.GramCompression
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments ChenLin.GramSchur ChenLin.CenteredEnergy
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def backRow (K : Kernel V) (n : ℕ) := center (rooted K (List.replicate n false))

def corr (K : Kernel V) : ℕ → Kernel V
  | 0 => 0
  | n+1 => ∑ i ∈ Finset.range (n+1), outer (vec K i) (backRow K (n-i))

omit [Nonempty V] in
theorem rank_image (x y u : V → ℝ) :
    applyK (outer x y) u = fun i => pair y u*x i := by
  funext i
  unfold applyK outer pair
  simp_rw [mul_assoc,avg_scale]; rw [mul_comm]

omit [Nonempty V] in
private theorem apply_sum_kernel {ι : Type*} (s : Finset ι) (F : ι → Kernel V) (v : V → ℝ) :
    applyK (∑ k ∈ s, F k) v = fun i => ∑ k ∈ s,applyK (F k) v i := by
  classical
  funext i
  simp only [applyK,Finset.sum_apply,avg,Finset.sum_mul,←Finset.sum_div]
  rw [Finset.sum_comm]

private theorem corr_recur (K : Kernel V) (n : ℕ) (u : V → ℝ) :
    applyK (corr K (n+1)) u = fun x => pair (backRow K n) u*bias K x+
      applyK (block K) (applyK (corr K n) u) x := by
  cases n with
  | zero =>
    funext x; simp [corr,applyK,avg,outer,vec,pair,backRow,center,rooted]
  | succ n =>
    simp only [corr,apply_sum_kernel,rank_image,applyK_sum]
    simp_rw [applyK_scale]
    funext x
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    change (∑ i ∈ Finset.range (n+1),pair (backRow K (n-i)) u*vec K (i+1) x)
      +pair (backRow K (n+1)) u*bias K x = _
    exact add_comm _ _

theorem center_apply {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (u : V → ℝ) :
    center (applyK K u) = fun i => avg u*bias K i+applyK (block K) (center u) i := by
  let m := avg u
  let v := center u
  have h : applyK K u = fun i => m-pair (bias K) v+(m*bias K i+applyK (block K) v i) := by
    conv_lhs => rw [reassemble u]
    funext i; exact step_formula _ (center_mean u) _ _
  have hz : avg (fun i => m*bias K i+applyK (block K) v i)=0 := by
    rw [avg_add,avg_scale,bias_mean hc,block_mean hc]; ring
  funext i
  change applyK K u i-avg (applyK K u)=_
  rw [h,avg_add,avg_const,hz]; ring

/-- The complete finite-rank identity on the centered subspace. -/
theorem compression_identity {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (n : ℕ)
    (u : V → ℝ) (hu : avg u=0) :
    center (applyWord K (List.replicate n true) u) = fun i =>
      powerVector (block K) u n i+applyK (corr K n) u i := by
  induction n with
  | zero => funext i; simp [List.replicate_zero,applyWord,center,hu,powerVector,corr,applyK]
  | succ n ih =>
    have hm := mean_output K (List.replicate n true) u hu
    simp only [adj,List.reverse_replicate,List.map_replicate,Bool.not_true] at hm
    change avg (applyWord K (List.replicate n true) u)=pair (backRow K n) u at hm
    rw [List.replicate_succ]
    change center (applyK K (applyWord K (List.replicate n true) u)) = _
    rw [center_apply hc,hm,ih,applyK_add,corr_recur]
    funext i; change _ = applyK (block K) (powerVector (block K) u n) i+_; ring

def rowCoeffs (q : ℝ) (μ : ℕ → ℝ) (n : ℕ) := (runFields q μ (List.replicate n false)).2

theorem row_eq {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    (n : ℕ) : backRow K n = evalFrom K 0 (rowCoeffs (degreeVariance K) (moments K) n) := by
  funext i
  change rooted K (List.replicate n false) i-density K (List.replicate n false)=_
  rw [fields_profile hc hq,fields_mean hc hq]; exact add_sub_cancel_left _ _

private theorem hs_sum {ι : Type*} (s : Finset ι) (F : ι → Kernel V) (G : Kernel V) :
    hs (∑ k ∈ s,F k) G = ∑ k ∈ s,hs (F k) G := by
  classical
  induction s using Finset.induction with
  | empty => simp [hs,avg]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk,hs_add,ih]

private theorem hs_sum_right {ι : Type*} (s : Finset ι) (F : ι → Kernel V) (G : Kernel V) :
    hs G (∑ k ∈ s,F k) = ∑ k ∈ s,hs G (F k) := by
  rw [hs_comm,hs_sum]; simp_rw [hs_comm G]

def corrGram (q : ℝ) (μ : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
    ((-1:ℝ)^j*signedMoment μ (j+i)) *
      gram μ (rowCoeffs q μ (n-j)) (rowCoeffs q μ (n-i))

/-- Squared Hilbert--Schmidt norm of the correction. -/
theorem correction_hs {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    (n : ℕ) : hs (corr K (n+1)) (corr K (n+1)) =
      (degreeVariance K)^2*corrGram (degreeVariance K) (moments K) n := by
  simp only [corr,hs_sum,hs_sum_right,outer_outer,shifted_moment hc hq,row_eq hc hq,eval_pair hc hq]
  unfold corrGram
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj; ring

/-- The kernel of B^(n+1). Starting at the first power avoids normalizing
the diagonal identity matrix. -/
def kernelPower (K : Kernel V) (n : ℕ) (i j : V) :=
  powerVector (block K) (fun x => block K x j) n i

omit [Nonempty V] in
theorem kernelPower_apply (K : Kernel V) (n : ℕ) (v : V → ℝ) :
    applyK (kernelPower K n) v = powerVector (block K) v (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    change (avg fun j => (avg fun z => block K i z*kernelPower K n z j)*v j) = _
    rw [ChenLin.GeometricTail.matrix_assoc]
    change applyK (block K) (applyK (kernelPower K n) v) i = _
    rw [ih]; rfl

private theorem power_mean {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (v : V → ℝ) (hv : avg v=0) (n : ℕ) : avg (powerVector (block K) v n)=0 := by
  cases n with
  | zero => exact hv
  | succ n => exact block_mean hc _

theorem power_energy {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    {β : ℝ} (hb : 0≤β) (hB : CenteredBound K β) (n : ℕ) (v : V → ℝ) (hv : avg v=0) :
    energy (powerVector (block K) v n) ≤ β^n*energy v := by
  induction n with
  | zero => simp [powerVector]
  | succ n ih =>
    calc
      _ ≤ _ := hB _ (power_mean hc v hv n)
      _ ≤ β*(β^n*energy v) := mul_le_mul_of_nonneg_left ih hb
      _ = _ := by ring

theorem kernelPower_hs {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) {β : ℝ} (hb : 0≤β) (hB : CenteredBound K β)
    (n : ℕ) : hs (kernelPower K n) (kernelPower K n) ≤ β^n*(1-2*degreeVariance K) := by
  have col (j : V) : avg (fun i => block K i j)=0 := by
    have he (i : V) : block K i j = (-1:ℝ)*block K j i := by rw [block_skew hc i j,neg_one_mul]
    simp_rw [he]; rw [avg_scale,block_row hc,mul_zero]
  have hcol (j : V) := power_energy hc hb hB n (fun i => block K i j) (col j)
  have hi : hs (kernelPower K n) (kernelPower K n) ≤ β^n*hs (block K) (block K) := by
    unfold hs
    rw [average_swap (fun i j => kernelPower K n i j*kernelPower K n i j),
        average_swap (fun i j => block K i j*block K i j),← avg_scale]
    exact average_mono hcol
  exact hi.trans (mul_le_mul_of_nonneg_left (energy_le hc hr) (pow_nonneg hb _))

theorem apply_hs (L : Kernel V) (u : V → ℝ) : energy (applyK L u) ≤ hs L L*energy u := by
  change (avg fun i => applyK L u i*applyK L u i) ≤ _
  rw [show hs L L*energy u=avg (fun i => energy (L i)*energy u) from (avg_right _ _).symm]
  apply average_mono; intro i
  change pair (L i) u * pair (L i) u ≤ _
  rw [←sq]; exact cauchy_sq _ _

omit [Nonempty V] in
private theorem power_eval (K : Kernel V) (n i : ℕ) (p : List ℝ) :
    powerVector (block K) (evalFrom K i p) n = evalFrom K (i+n) p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powerVector,ih,apply_eval]; rfl

def mixedTrace (q : ℝ) (μ : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), series (fun j => (-1:ℝ)^i*signedMoment μ (i+j))
    (n+1) (rowCoeffs q μ (n-i))

/-- Exact signed mixed trace entering the Frobenius bound. -/
theorem correction_trace {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    (n : ℕ) : hs (kernelPower K n) (corr K (n+1)) =
      degreeVariance K * mixedTrace (degreeVariance K) (moments K) n := by
  simp only [corr,hs_sum_right,hs_outer,kernelPower_apply,row_eq hc hq,power_eval,Nat.zero_add,
    eval_pair_right,shifted_moment hc hq,series_scale,mixedTrace,Finset.mul_sum]

/-- Centered compression bounded by its Frobenius norm, retaining the exact
mixed trace with the skew power. -/
theorem compression_hs_bound {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) (hq : 0<degreeVariance K)
    {β : ℝ} (hb : 0≤β) (hB : CenteredBound K β) (n : ℕ) (v : V → ℝ) (hv : avg v=0) :
    let q := degreeVariance K
    let μ := moments K
    energy (center (applyWord K (List.replicate (n+1) true) v)) ≤
      (β^n*(1-2*q)+2*q*mixedTrace q μ n+q^2*corrGram q μ n)*energy v := by
  let L := kernelPower K n
  let C := corr K (n+1)
  have he : center (applyWord K (List.replicate (n+1) true) v) = applyK (L+C) v := by
    rw [compression_identity hc _ _ hv,← kernelPower_apply]
    funext i; simp [L,C,applyK,add_mul]
  have h := hs_sq_add L C
  dsimp only [L,C] at h
  rw [correction_trace hc hq,correction_hs hc hq] at h
  have hh := kernelPower_hs hc hr hb hB n
  dsimp only
  rw [he]
  apply (apply_hs _ _).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  change hs (kernelPower K n+corr K (n+1)) (kernelPower K n+corr K (n+1)) ≤ _
  linarith only [h,hh]

private theorem rms_bound_of_energy {v u : V → ℝ} {d : ℝ} (hd : 0≤d)
    (h : energy v≤d*energy u) : rms v ≤ Real.sqrt d*rms u := by
  have he : (Real.sqrt d*rms u)^2=d*energy u := by rw [mul_pow,rms_sq,Real.sq_sqrt hd]
  have hsq : rms v^2 ≤ (Real.sqrt d*rms u)^2 := by rw [rms_sq,he]; exact h
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Operator-norm variant, using the exact Frobenius norm of the finite-rank
correction and the spectral radius for the bare skew power. -/
theorem compression_op_bound {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hq : 0<degreeVariance K) {β : ℝ} (hb : 0≤β) (hB : CenteredBound K β)
    (n : ℕ) (v : V → ℝ) (hv : avg v=0) :
    let q := degreeVariance K
    let μ := moments K
    energy (center (applyWord K (List.replicate (n+1) true) v)) ≤
      (Real.sqrt (β^(n+1))+Real.sqrt (q^2*corrGram q μ n))^2*energy v := by
  let X := powerVector (block K) v (n+1)
  let C := corr K (n+1)
  have hX := rms_bound_of_energy (pow_nonneg hb _) (power_energy hc hb hB (n+1) v hv)
  have hC := rms_bound_of_energy (hs_square_nonneg C) (apply_hs C v)
  have h := rms_linear 1 X (applyK C v)
  simp only [one_mul,abs_one] at h
  have hsum : rms (fun i => X i+applyK C v i) ≤ (Real.sqrt (β^(n+1))+Real.sqrt (hs C C))*rms v := by
    calc
      _ ≤ rms X+rms (applyK C v) := h
      _ ≤ _ := add_le_add hX hC
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (by exact Real.sqrt_nonneg _ : 0≤rms (fun i => X i+applyK C v i)) hsum 2
  rw [rms_sq,mul_pow,rms_sq] at hs
  dsimp only
  rw [compression_identity hc _ _ hv,←correction_hs hc hq]
  exact hs

#print axioms compression_op_bound
#print axioms compression_hs_bound
#print axioms compression_identity
#print axioms correction_hs
end
end ChenLin.GramCompression






