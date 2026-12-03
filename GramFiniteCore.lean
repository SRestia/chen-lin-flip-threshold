import GramCells
import TripleTransfer

/-! Interpretation of the ten subdivision trees for both orientations of
a real finite tournament kernel. -/
namespace ChenLin.GramFinite
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramRate ChenLin.GramCells

def lower : ℕ → ℚ
  | 4 => 1189/10000
  | 5 => 131/1000
  | 6 => 1087/7500
  | 7 => 1219/7500
  | 8 => 1127/6000
  | 9 => 1073/5000
  | _ => 0

def domainLo (high : Bool) (n : ℕ) : ℚ := if high then 23/100 else lower n
def domainHi (high : Bool) : ℚ := if high then 1/3 else 23/100
def maxLength (high : Bool) : ℕ := if high then 7 else 9

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem same_repeat (K : Kernel V) (b : Bool) (n : ℕ) (f : V→ℝ) :
    applyWord (step K b) (List.replicate n true) f=applyWord K (List.replicate n b) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    change applyK (step K b) (applyWord (step K b) (List.replicate n true) f) = _
    rw [ih]; rfl

theorem target_range (high : Bool) {q : ℝ} (hq : q∈Set.Icc 0 (1/3:ℝ)) :
    target high q∈Set.Ioc 0 1 := by
  cases high
  · have hq0 := hq.1
    have hh := hq.2
    have hc := ChenLin.ShortGram.constants
    dsimp [target,ChenLin.ShortGram.rate]
    constructor
    · nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hc.2.1.le),hh,sq_nonneg q,hq0]
    · nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hc.1.le),
        mul_nonneg hq0 (sub_nonneg.mpr hh)]
  · norm_num [target]

theorem triple_target {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j∈Set.Icc 0 2) (high b : Bool) (u : V→ℝ) :
    rms (applyWord K (List.replicate 3 b) u) ≤
      target high (degreeVariance K)^((3:ℝ)-ChenLin.ShortGram.P)*rms u := by
  have hq : degreeVariance K∈Set.Icc 0 (1/3:ℝ) :=
    ⟨average_nonneg fun i=>sq_nonneg _,degreeVariance_le_third hr hc⟩
  have hs := target_range high hq
  have h := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (y:=0)
    (z:=(3:ℝ)-ChenLin.ShortGram.P) (by linarith [ChenLin.ShortGram.constants.2.2.1])
  rw [Real.rpow_zero] at h
  have hR : 0≤rms u := Real.sqrt_nonneg _
  have h' := mul_le_mul_of_nonneg_right h hR
  rw [one_mul] at h'
  exact (ChenLin.TripleContraction.three_contraction hc hr b u).trans h'

theorem interpret {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j∈Set.Icc 0 2) (high b : Bool) (n : ℕ) (ht : 4≤n+1)
    (hq : 0<degreeVariance K) (hlo : (domainLo high (n+1):ℝ)≤degreeVariance K)
    (hhi : degreeVariance K≤(domainHi high:ℝ))
    (tree : Tree) (hcheck : verify high n tree (root (domainLo high (n+1)) (domainHi high))=true)
    (u : V → ℝ) : rms (applyWord K (List.replicate (n+1) b) u) ≤
      target high (degreeVariance K)^(((n+1:ℕ):ℝ)-ChenLin.ShortGram.P)*rms u := by
  let L := step K b
  have hC : ∀i j,L i j+L j i=2 := by intro i j; cases b <;> exact hc _ _
  have hR : ∀i j,L i j ∈ Set.Icc 0 2 := by intro i j; cases b <;> exact hr _ _
  have hVar : degreeVariance L=degreeVariance K := by
    cases b
    · exact transpose_variance hc
    · rfl
  have hpart : high=false → degreeVariance K≤0.23 := by
    intro hs; subst high; norm_num [domainHi] at hhi ⊢; linarith only [hhi]
  have h := from_table (K:=L) hC hR (hVar.symm ▸ hq) high (hVar.symm ▸ hlo) (hVar.symm ▸ hhi)
    (hVar.symm ▸ hpart) n ht tree hcheck u
  rw [hVar,same_repeat] at h
  have hs := target_range high ⟨hq.le,degreeVariance_le_third hr hc⟩
  let T := target high (degreeVariance K)
  let e := ((n+1:ℕ):ℝ)-ChenLin.ShortGram.P
  have he : (T^e)^2=T^(2*e) := by rw [←Real.rpow_two,←Real.rpow_mul hs.1.le]; congr 1;ring
  have hh : rms (applyWord K (List.replicate (n+1) b) u)^2 ≤ (T^e*rms u)^2 := by
    rw [mul_pow,he,rms_sq,rms_sq]; exact h
  exact le_of_sq_le_sq hh (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.sqrt_nonneg _))

#print axioms interpret
end
end ChenLin.GramFinite


