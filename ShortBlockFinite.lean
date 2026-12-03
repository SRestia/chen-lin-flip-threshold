import ShortBlockOperator
import SkewKernelNorm
import CenteredEnergy

/-! The centered spectral hypotheses for the short-block Schur bounds hold
for every finite normalized complete kernel. -/

namespace ChenLin.ShortBlock
open ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath ChenLin.ShortGram
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem centered_sharp {K : Kernel V} (hc : ∀ i j, K i j+K j i=2) (hr : ∀ i j, K i j ∈ Set.Icc 0 2) :
    CenteredBound K a := by
  let w : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
  let A := fun i j => K i j-1
  have hcV : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ i, 0 ≤ w i := fun _ => inv_nonneg.mpr hcV.le
  have hsum : ∑ i, w i = 1 := by simp [w,hcV.ne']
  have hsk (i j : V) : A j i = -A i j := by dsimp [A]; linarith [hc i j]
  have hbd (i j : V) : |A i j| ≤ 1 := by
    dsimp [A]; exact abs_le.mpr ⟨by linarith [(hr i j).1],by linarith [(hr i j).2]⟩
  have hnorm (u : V → ℝ) : SkewNorm.squareNorm w u = energy u := by
    simp only [SkewNorm.squareNorm,energy,pair,avg,w,sq,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hact (u : V → ℝ) : SkewNorm.action w A u = applyK A u := by
    funext i
    simp only [SkewNorm.action,applyK,w,avg,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _; ring
  intro v hv
  have hh := SkewNorm.skew_kernel_square_norm w hw hsum A hsk hbd v
  rw [hact,hnorm,hnorm,show (2/Real.pi)^2 = a by norm_num [a,div_pow]] at hh
  have hA (i : V) : applyK A v i = applyK K v i := by
    simp only [applyK,A,sub_mul,one_mul,avg_sub,hv,sub_zero]
  let t := pair (bias K) v
  let y := applyK (block K) v
  have hstep (i : V) : applyK A v i = -t+y i := by
    rw [hA]
    simpa [t,y] using step_formula (K:=K) v hv 0 i
  have hz := block_mean hc v
  have hE : energy (applyK A v) = t^2+energy y := by
    have hp (i : V) : (-t+y i)*(-t+y i) = t^2+(-2*t)*y i+y i*y i := by ring
    unfold energy pair
    simp_rw [hstep,hp,avg_add,avg_const,avg_scale]
    change t^2+(-2*t)*avg (applyK (block K) v)+_ = _
    rw [hz]; ring
  rw [hE] at hh
  linarith only [hh,sq_nonneg t]

/-- The two complementary caps on the centered block, for mean-zero input. -/
theorem centered_min {K : Kernel V} (hc : ∀ i j, K i j+K j i=2) (hr : ∀ i j, K i j ∈ Set.Icc 0 2)
    (v : V → ℝ) (hv : avg v=0) :
    energy (applyK (block K) v) ≤ min a (1/2-degreeVariance K)*energy v := by
  rw [min_mul_of_nonneg _ _ (energy_nonneg v)]
  exact le_min (centered_sharp hc hr v hv) (CenteredEnergy.image_variance_bound hc hr v)

/-- Unconditional low-variance estimates for t=1 and t=2, in either direction. -/
theorem short_segments_finite {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ∈ Set.Ioc 0 0.23)
    (b : Bool) (n : ℕ) (hn : n=1 ∨ n=2) (f : V → ℝ) :
    rms (applyWord K (List.replicate n b) f) ≤ rate (degreeVariance K)^((n:ℝ)-P)*rms f :=
  short_segments hc (centered_sharp hc hr) hq b n hn f

#print axioms centered_min
#print axioms short_segments_finite
end
end ChenLin.ShortBlock

