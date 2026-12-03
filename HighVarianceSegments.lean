import FrozenBoxCheck
import GeometricMajorant
import HighVarianceMeans

/-! The finite rational rectangles and the host moments together give the
large-variance, long-segment estimate over the full stated range. -/
namespace ChenLin.HighVarianceSegments
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.MassRatios ChenLin.MomentResolvent ChenLin.GeometricTail
open ChenLin.GeometricMajorant ChenLin.HighVarianceMeans ChenLin.FrozenBox
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem frozen_host_prefix {K : Kernel V} (hc : ∀ i j, K i j + K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ∈ Set.Icc (1/4) (5/16)) :
    ∃ N ∈ Set.Icc 14 40, conclusion (mass K) N := by
  let q := degreeVariance K
  let β := 1/2-q
  let x := moment K 1/(β*q)
  have hq0 : 0<q := by change q∈_ at hq; linarith [hq.1]
  have hβ : 0<β := by dsimp [β,q]; linarith [hq.2]
  have hstep : moment K 1 ≤ β*q := by simpa [β,q,moment_zero] using moment_step hc hr 0
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (moment_nonneg _ _) (mul_pos hβ hq0).le,
    (div_le_one (mul_pos hβ hq0)).2 hstep⟩
  have hμ : q*(β*x) = moment K 1 := by dsimp [x]; field_simp
  apply rectangle (q := q) (x := x) hq hx
  intro b _
  let s : ℝ := b.nu
  let q₀ : ℝ := b.q0
  refine ⟨residual K s,seq (refA q₀ s),seq (refC q₀ s),?_,?_⟩
  · intro i
    obtain ⟨h,hu⟩ := residual_bounds hc hr s i
    refine ⟨h,hu.trans_eq ?_⟩
    change β^i*(s^2*q+(β-2*s)*moment K 1) = β^i*(q*(s^2+(β-2*s)*(β*x)))
    rw [←hμ]; ring
  constructor
  · exact refA_rec q₀ s
  · exact refC_rec q₀ s
  · intro n
    have h := frozen_coefficients hc q₀ s n
    have htail (J f : ℕ → ℝ) : lag 6 (convolve (evenSeq J) f) n = sumR (fun i => signedR i (J i*f (n-6-2*i))) (terms n) := tail_eq J f n
    rw [atom_rec,htail] at h
    have he : moment K 1-s*degreeVariance K = q*(β*x-s) := by
      change moment K 1-s*q = _
      linarith only [hμ]
    rw [he] at h
    exact h
  · exact mass_mem_unit hr hc hq.1

theorem all_means {K : Kernel V} (hc : ∀ i j, K i j + K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : 0.23 ≤ degreeVariance K)
    (n : ℕ) (hn : 0<n) : mean K true n ≤ (0.798:ℝ)^(n-1) := by
  by_cases h1 : degreeVariance K ≤ 1/4
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [mean_eq_mass] using transition_means hc hr ⟨hq,h1⟩ k
  by_cases h2 : 5/16 ≤ degreeVariance K
  · exact geometric_means hr hc h2 n hn
  obtain ⟨N,hN,hs,ht⟩ := frozen_host_prefix hc hr ⟨(not_le.mp h1).le,(not_le.mp h2).le⟩
  apply geometric_of_prefix hr true (N := N) (by norm_num) (by have := hN.1; omega) _ _ n hn
  · intro j hj hj'; rw [mean_eq_mass,show (0.798:ℝ) = 399/500 by norm_num]; exact hs j hj hj'
  · rw [mean_eq_mass,show (0.798:ℝ) = 399/500 by norm_num]; exact ht

/-- The manuscript's entire high-variance tail, on the original hosts. -/
theorem high_variance_segments {K : Kernel V} (hc : ∀ i j, K i j + K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : 0.23 ≤ degreeVariance K)
    (b : Bool) (n : ℕ) (hn : 8 ≤ n) (f : V → ℝ) :
    rms (applyWord K (List.replicate n b) f) ≤ (0.87:ℝ)^((n:ℝ)-ShortGram.P)*rms f :=
  all_high_blocks hr (all_means hc hr hq) b n hn f

#print axioms frozen_host_prefix
#print axioms high_variance_segments
end
end ChenLin.HighVarianceSegments
