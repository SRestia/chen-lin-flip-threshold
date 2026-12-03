import GramMomentDomain
import RationalBox

/-! Every finite tournament kernel has contractive third transfer power.
Eight closed rational cells and five independent upper moment bounds suffice. -/

namespace ChenLin.TripleContraction
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments ChenLin.GramCompression ChenLin.GramSchur
  ChenLin.GramMomentDomain ChenLin.RationalBox

abbrev β : ℚ := 41/100

def loss (q a b : Expr) := 3-q*(2+q)+(1-2*q)*a-b
def row (q a b : Expr) := (1-q)^2+(2*q-1)*a+b
def comp (q a b : Expr) := (1-2*q)*(Expr.lit β)^2+4*q*b+q^2*(1+2*a)
def mixed (q a b c d e : Expr) :=
  (1-q)^4+a^3*q^2+a^2*(2*q*(q*(q+1)-1))+
    a*(2*b*q*(q-1)+2*c*q+q*(q*(q*(q+6)-11)+6)-1)+
    b*(q*(q*(2*q+6)-12)+5)+c*(q*(3*q+4)-3)+d*(2*q-1)+e

def tests : List Expr :=
  let q := Expr.var 0
  let a := Expr.var 1
  let b := Expr.var 2
  let d := 1-(comp q a b+q*row q a b)
  let l := loss q a b
  [d,l,l*d-mixed q a b (Expr.var 3) (Expr.var 4) (Expr.var 5)]

def cellβ (k : Fin 8) := min β (1/2-(k:ℚ)/24)

def boxes (k : Fin 8) : ℕ → Box
  | 0 => ⟨(k:ℚ)/24,((k:ℚ)+1)/24⟩
  | n+1 => ⟨0,(cellβ k)^(n+1)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem certificate : ∀ k : Fin 8, (tests.all fun e => decide (0≤(e.box (boxes k)).lo))=true := by
  intro k; fin_cases k <;> cbv

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

private theorem moment_geometric {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hq : 0<degreeVariance K) {b : ℝ} (hb : 0≤b) (hB : CenteredBound K b) (n : ℕ) :
    moments K n≤b^n := by
  induction n with
  | zero => simp [moment_zero hq]
  | succ n ih =>
    rw [pow_succ']
    exact (moment_le hc hq hB n).trans (mul_le_mul_of_nonneg_left ih hb)

def vals (q : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => q
  | n+1 => M (n+1)

private theorem box_cover {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) (hq : 0<degreeVariance K)
    (hB : CenteredBound K (β:ℝ)) : ∃ k : Fin 8, ∀ i,
      (boxes k i).Has (vals (degreeVariance K) (moments K) i) := by
  let q := degreeVariance K
  have hq0 : 0≤q := hq.le
  have hq1 : q≤1/3 := degreeVariance_le_third hr hc
  have hcell : ∃ k : Fin 8, ((k:ℕ):ℝ)/24≤q ∧ q≤(((k:ℕ):ℝ)+1)/24 := by
    by_cases h0 : q≤1/24
    · exact ⟨0,by norm_num; exact hq0,by norm_num; exact h0⟩
    by_cases h1 : q≤2/24
    · exact ⟨1,by norm_num; linarith,by norm_num at *; linarith⟩
    by_cases h2 : q≤3/24
    · exact ⟨2,by norm_num at *; linarith,by norm_num at *; linarith⟩
    by_cases h3 : q≤4/24
    · exact ⟨3,by norm_num at *; linarith,by norm_num at *; linarith⟩
    by_cases h4 : q≤5/24
    · exact ⟨4,by norm_num at *; linarith,by norm_num at *; linarith⟩
    by_cases h5 : q≤6/24
    · exact ⟨5,by norm_num at *; linarith,by norm_num at *; linarith⟩
    by_cases h6 : q≤7/24
    · exact ⟨6,by norm_num at *; linarith,by norm_num at *; linarith⟩
    exact ⟨7,by norm_num at *; linarith,by norm_num at *; linarith⟩
  obtain ⟨k,hk⟩ := hcell
  have hb0 : 0≤(cellβ k:ℝ) := by
    simp only [cellβ,Rat.cast_min,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_natCast]
    apply le_min (by norm_num [β]); linarith [hk.1]
  have hb : CenteredBound K (cellβ k:ℝ) := by
    intro v hv
    rw [show (cellβ k:ℝ)=min (β:ℝ) (1/2-((k:ℕ):ℝ)/24) by norm_num [cellβ]]
    rw [min_mul_of_nonneg _ _ (energy_nonneg v)]
    apply le_min (hB v hv)
    exact (ChenLin.CenteredEnergy.image_variance_bound hc hr v).trans (mul_le_mul_of_nonneg_right (by change 1/2-q≤_;linarith [hk.1]) (energy_nonneg v))
  refine ⟨k,?_⟩; intro i
  cases i with
  | zero => simpa [boxes,Box.Has,vals,q] using hk
  | succ n =>
    refine ⟨by simpa [boxes,vals] using moment_nonneg hq (n+1),?_⟩
    simpa [boxes,vals] using moment_geometric hc hq hb0 hb (n+1)

theorem cert_correct {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j ∈ Set.Icc 0 2) (hq : 0<degreeVariance K)
    (hB : CenteredBound K (β:ℝ)) :
    ∀ e∈tests, 0≤e.real (vals (degreeVariance K) (moments K)) := by
  obtain ⟨k,hk⟩ := box_cover hc hr hq hB
  intro e he
  exact Expr.nonnegative hk e (of_decide_eq_true (List.all_eq_true.mp (certificate k) e he))

#print axioms certificate
end
end ChenLin.TripleContraction




