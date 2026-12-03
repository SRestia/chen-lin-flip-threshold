import GramFiniteCore
import GramDataLow4
import GramDataLow5
import GramDataLow6
import GramDataLow7
import GramDataLow8
import GramDataLow9
import GramDataHigh4
import GramDataHigh5
import GramDataHigh6
import GramDataHigh7

/-! Complete finite ranges above length three, for both orientations. -/
namespace ChenLin.GramFinite
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramRate ChenLin.GramCells

theorem tables (high : Bool) (n : ℕ) (h4 : 4≤n+1) (hmax : n+1 ≤ maxLength high) :
    ∃ tree, verify high n tree (root (domainLo high (n+1)) (domainHi high))=true := by
  have h3 : 3≤n := by omega
  cases high with
  | false =>
    have h8 : n≤8 := by change n+1≤9 at hmax; omega
    interval_cases n
    · exact ⟨GramDataLow4.table,GramDataLow4.checked⟩
    · exact ⟨GramDataLow5.table,GramDataLow5.checked⟩
    · exact ⟨GramDataLow6.table,GramDataLow6.checked⟩
    · exact ⟨GramDataLow7.table,GramDataLow7.checked⟩
    · exact ⟨GramDataLow8.table,GramDataLow8.checked⟩
    · exact ⟨GramDataLow9.table,GramDataLow9.checked⟩
  | true =>
    have h6 : n≤6 := by change n+1≤7 at hmax; omega
    interval_cases n
    · exact ⟨GramDataHigh4.table,GramDataHigh4.checked⟩
    · exact ⟨GramDataHigh5.table,GramDataHigh5.checked⟩
    · exact ⟨GramDataHigh6.table,GramDataHigh6.checked⟩
    · exact ⟨GramDataHigh7.table,GramDataHigh7.checked⟩

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem finite_segments {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j∈Set.Icc 0 2) (high b : Bool) (t : ℕ) (h4 : 4≤t)
    (hmax : t ≤ maxLength high) (hq : 0<degreeVariance K)
    (hlo : (domainLo high t:ℝ)≤degreeVariance K) (hhi : degreeVariance K≤(domainHi high:ℝ))
    (u : V→ℝ) : rms (applyWord K (List.replicate t b) u) ≤
      target high (degreeVariance K)^((t:ℝ)-ChenLin.ShortGram.P)*rms u := by
  cases t with
  | zero => omega
  | succ n =>
    obtain ⟨tree,hcheck⟩ := tables high n h4 hmax
    exact interpret hc hr high b n h4 hq hlo hhi tree hcheck u

#print axioms finite_segments
end
end ChenLin.GramFinite



