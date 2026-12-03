import GramCompression

/-! Moment coordinates and the range of their successive ratios. This
justifies the one- and two-parameter box subdivision used for finite words. -/
namespace ChenLin.GramMomentDomain
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments ChenLin.GramCompression
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

private theorem vec_mean {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (n : ℕ) : avg (vec K n)=0 := by
  cases n with
  | zero => exact bias_mean hc
  | succ n => exact block_mean hc _

omit [Nonempty V] in
theorem moment_zero {K : Kernel V} (hq : 0<degreeVariance K) : moments K 0=1 := by
  simp [moments,powerVector,bias_energy,hq.ne']

omit [Nonempty V] in
theorem moment_nonneg {K : Kernel V} (hq : 0<degreeVariance K) (n : ℕ) : 0 ≤ moments K n :=
  div_nonneg (energy_nonneg _) hq.le

theorem moment_le {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    {β : ℝ} (hB : CenteredBound K β) (n : ℕ) : moments K (n+1) ≤ β*moments K n := by
  unfold moments
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hB _ (vec_mean hc n)) hq.le

theorem moment_logconvex {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    (n : ℕ) : moments K (n+1)^2 ≤ moments K n*moments K (n+2) := by
  have hm : pair (vec K n) (vec K (n+2)) = -energy (vec K (n+1)) :=
    block_adjoint hc (vec K n) (vec K (n+1))
  have h := cauchy_sq (vec K n) (vec K (n+2))
  rw [hm,neg_sq] at h
  unfold moments
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- The denominator may vanish, so the zero pivot is included. -/
private theorem propagate {M : ℕ → ℝ} {β r : ℝ} (hp : ∀ n,0≤M n)
    (hu : ∀ n,M (n+1)≤β*M n) (hl : ∀n,M (n+1)^2≤M n*M (n+2))
    (t : ℕ) (h : r*M t≤M (t+1)) (k : ℕ) :
    r*M (t+k)≤M (t+k+1) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases eq_or_lt_of_le (hp (t+k)) with hz|hz
    · have hn := hu (t+k)
      rw [← hz,mul_zero] at hn
      have h0 := le_antisymm hn (hp _)
      change r*M (t+k+1) ≤ _
      rw [h0,mul_zero]; exact hp _
    · have p := mul_le_mul_of_nonneg_right ih (hp (t+k+1))
      have hprod : M (t+k)*(r*M (t+k+1)) ≤ M (t+k)*M (t+k+2) := by nlinarith only [p,hl (t+k)]
      exact (mul_le_mul_iff_right₀ hz).mp hprod

private theorem lerp_exists {a b c : ℝ} (hlo : a≤c) (hhi : c≤b) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, c=a+(b-a)*z := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with he|hl
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩; linarith
  · refine ⟨(c-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hl.le),
      (div_le_one (sub_pos.mpr hl)).2 (by linarith)⟩,?_⟩
    field_simp [(sub_pos.mpr hl).ne']; ring

/-- The first ratio `μ` lies in [0,β] and the second ratio `η` in [μ,β].
All later ratios remain between η and β, including vanishing moments. -/
theorem moment_domain {K : Kernel V} (hc : ∀i j,K i j+K j i=2) (hq : 0<degreeVariance K)
    {β : ℝ} (hB : CenteredBound K β) :
    ∃ z₁ ∈ Set.Icc (0:ℝ) 1, ∃ z₂ ∈ Set.Icc (0:ℝ) 1,
      let M := moments K
      let μ := β*z₁
      let η := μ+(β-μ)*z₂
      M 0=1 ∧ M 1=μ ∧ M 2=μ*η ∧
        (∀ k, μ*M k≤M (k+1)) ∧
        (∀ k, η*M (k+1)≤M (k+2)) ∧ (∀ k,M (k+1)≤β*M k) := by
  let M := moments K
  let μ := M 1
  have hp := moment_nonneg hq
  have hu := moment_le hc hq hB
  have hl := moment_logconvex hc hq
  have hzero : M 0=1 := moment_zero hq
  have hμ0 : 0≤μ := hp 1
  have hμ1 : μ≤β := by simpa only [moment_zero hq,mul_one] using hu 0
  obtain ⟨z,hz,hm⟩ := lerp_exists hμ0 hμ1
  simp only [zero_add,sub_zero] at hm
  let η := if μ=0 then 0 else M 2/μ
  have heq : M 2=μ*η ∧ μ≤η ∧ η≤β := by
    by_cases hh : μ=0
    · have h2 := hu 1
      change M 2≤β*μ at h2
      rw [hh,mul_zero] at h2
      have hβ : 0≤β := hμ0.trans hμ1
      simp [η,hh,le_antisymm h2 (hp _),hβ]
    · have hpos := lt_of_le_of_ne hμ0 (Ne.symm hh)
      have h2 := hl 0
      rw [moment_zero hq,one_mul] at h2
      have hu2 := hu 1
      simp only [η,if_neg hh]
      exact ⟨by field_simp,(le_div_iff₀ hpos).2 (by simpa [μ,M,pow_two] using h2),
        (div_le_iff₀ hpos).2 hu2⟩
  obtain ⟨y,hy,hy_eq⟩ := lerp_exists heq.2.1 heq.2.2
  refine ⟨z,hz,y,hy,?_⟩
  dsimp only
  rw [← hm,← hy_eq]
  refine ⟨hzero,rfl,heq.1,?_,?_,hu⟩
  · intro k; simpa using propagate hp hu hl 0 (r:=μ) (by change μ*M 0≤μ; rw [hzero,mul_one]) k
  · intro k
    have h := propagate hp hu hl 1 (r:=η) (by change η*μ≤M 2; rw [heq.1,mul_comm]) k
    simpa only [Nat.add_comm 1 k,Nat.add_assoc] using h

#print axioms moment_domain
end
end ChenLin.GramMomentDomain



