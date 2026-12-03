import TripleContraction

namespace ChenLin.TripleContraction
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments ChenLin.GramCompression ChenLin.GramSchur
  ChenLin.GramMomentDomain ChenLin.RationalBox

abbrev forward : List Bool := [true,true,true]
abbrev reverseWord : List Bool := [false,false,false]
abbrev gramWord : List Bool := [false,false,false,true,true,true]

private abbrev qv := Expr.var 0
private abbrev av := Expr.var 1
private abbrev bv := Expr.var 2
private abbrev cv := Expr.var 3
private abbrev dv := Expr.var 4
private abbrev ev := Expr.var 5

@[local simp] private theorem real1 (v : ℕ → ℝ) : Expr.real v 1=1 := by change ((1:ℚ):ℝ)=1; norm_num
@[local simp] private theorem real2 (v : ℕ → ℝ) : Expr.real v 2=2 := by change ((2:ℚ):ℝ)=2; norm_num
@[local simp] private theorem real3 (v : ℕ → ℝ) : Expr.real v 3=3 := by change ((3:ℚ):ℝ)=3; norm_num
@[local simp] private theorem real4 (v : ℕ → ℝ) : Expr.real v 4=4 := by change ((4:ℚ):ℝ)=4; norm_num
@[local simp] private theorem real5 (v : ℕ → ℝ) : Expr.real v 5=5 := by change ((5:ℚ):ℝ)=5; norm_num
@[local simp] private theorem real6 (v : ℕ → ℝ) : Expr.real v 6=6 := by change ((6:ℚ):ℝ)=6; norm_num
@[local simp] private theorem real11 (v : ℕ → ℝ) : Expr.real v 11=11 := by change ((11:ℚ):ℝ)=11; norm_num
@[local simp] private theorem real12 (v : ℕ → ℝ) : Expr.real v 12=12 := by change ((12:ℚ):ℝ)=12; norm_num

private theorem explicit_fields (q : ℝ) (M : ℕ → ℝ) (h0 : M 0=1) :
    (runFields q M gramWord).1 = (loss qv av bv).real (vals q M) ∧
    gram M (runFields q M reverseWord).2 (runFields q M reverseWord).2 =
      (row qv av bv).real (vals q M) ∧
    gram M (runFields q M gramWord).2 (runFields q M gramWord).2 =
      (mixed qv av bv cv dv ev).real (vals q M) ∧
    (β:ℝ)^2*(1-2*q)+2*q*mixedTrace q M 2+q^2*corrGram q M 2 =
      (comp qv av bv).real (vals q M) := by
  constructor
  · norm_num [gramWord,runFields,sign,series,signedMoment,loss,qv,av,bv,vals,h0]; ring
  constructor
  · norm_num [reverseWord,runFields,sign,gram,series,signedMoment,row,qv,av,bv,vals,h0]; ring
  constructor
  · norm_num [gramWord,runFields,sign,gram,series,signedMoment,mixed,qv,av,bv,cv,dv,ev,vals,h0]; ring
  · norm_num [mixedTrace,corrGram,Finset.sum_range_succ,rowCoeffs,List.replicate_succ,runFields,sign,
      gram,series,signedMoment,comp,qv,av,bv,vals,h0,β]; ring

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem forward_three {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) (hq : 0<degreeVariance K) (u : V → ℝ) :
    energy (applyWord K forward u) ≤ energy u := by
  let q := degreeVariance K
  let M := moments K
  let x := vals q M
  have hB : CenteredBound K (β:ℝ) := by
    intro v hv
    exact (centered_sharp hc hr v hv).trans (mul_le_mul_of_nonneg_right
      (by norm_num [β]; linarith [ChenLin.ShortGram.a_bounds.2]) (energy_nonneg v))
  obtain ⟨hL,hV,hM,hC⟩ := explicit_fields q M (moment_zero hq)
  let d := (comp qv av bv).real x
  have hd (v : V → ℝ) (hv : avg v=0) : energy (center (applyWord K forward v))≤ d*energy v := by
    have h := compression_hs_bound hc hr hq (by norm_num [β] : 0≤(β:ℝ)) hB 2 v hv
    change energy (center (applyWord K forward v))≤
      ((β:ℝ)^2*(1-2*q)+2*q*mixedTrace q M 2+q^2*corrGram q M 2)*energy v at h
    rwa [hC] at h
  have htest := cert_correct hc hr hq hB
  have hD := htest (1-(comp qv av bv+qv*row qv av bv)) (List.Mem.head _)
  have hLo := htest (loss qv av bv) (List.Mem.tail _ (List.Mem.head _))
  have hDe := htest (loss qv av bv*(1-(comp qv av bv+qv*row qv av bv))-
      mixed qv av bv cv dv ev) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  change 0≤(1-(comp qv av bv+qv*row qv av bv)).real x at hD
  change 0≤(loss qv av bv).real x at hLo
  change 0≤(loss qv av bv*(1-(comp qv av bv+qv*row qv av bv))-mixed qv av bv cv dv ev).real x at hDe
  simp only [Expr.real_sub,Expr.real_add,Expr.real_mul,real1] at hD hDe
  change 0≤1-(d+q*(row qv av bv).real x) at hD
  change 0≤(loss qv av bv).real x*(1-(d+q*(row qv av bv).real x))-(mixed qv av bv cv dv ev).real x at hDe
  have h := word_schur_of_fields hc hq forward d 1 0 hd (by ring) (by
    change d+q*gram M (runFields q M reverseWord).2 (runFields q M reverseWord).2≤1 ∧
      0≤0+(runFields q M gramWord).1 ∧
      gram M (runFields q M gramWord).2 (runFields q M gramWord).2 ≤
        (0+(runFields q M gramWord).1)*(1-(d+q*gram M (runFields q M reverseWord).2 (runFields q M reverseWord).2))
    rw [hV,hL,hM,zero_add]
    exact ⟨sub_nonneg.mp hD,hLo,sub_nonneg.mp hDe⟩) u
  simpa using h

/-- All finite hosts, both orientations, with no variance cutoff. -/
theorem three_contraction {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) (b : Bool) (u : V → ℝ) :
    rms (applyWord K (List.replicate 3 b) u) ≤ rms u := by
  by_cases hq : degreeVariance K=0
  · exact regular_word_contraction (fun i j => (hr i j).1) hc ((zero_variance_iff K).mp hq) _ _
  have hpos : 0<degreeVariance K :=
    lt_of_le_of_ne (average_nonneg fun i => sq_nonneg _) (Ne.symm hq)
  let L := step K b
  have hC : ∀i j,L i j+L j i=2 := by intro i j; cases b <;> exact hc _ _
  have hR : ∀i j,L i j ∈ Set.Icc 0 2 := by intro i j; cases b <;> exact hr _ _
  have hL : degreeVariance L=degreeVariance K := by
    cases b
    · exact transpose_variance hc
    · rfl
  have hz := forward_three hC hR (hL.symm ▸ hpos) u
  have hpower : applyWord L forward u=applyWord K (List.replicate 3 b) u := by rfl
  rw [hpower] at hz
  exact le_of_sq_le_sq (by rw [rms_sq,rms_sq]; exact hz) (by exact Real.sqrt_nonneg _ : 0≤rms u)

#print axioms three_contraction
#print axioms forward_three
end
end ChenLin.TripleContraction



