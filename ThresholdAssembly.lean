import FlipThresholdUpper
import HighVarianceSegments
import LongRowTransfer
import LongBoxTable
import TripleTransfer
import HighShortTransfer

/-! Assembly for the exact finite-tournament liminf. Every remaining
short-segment obligation comes with its length and variance interval. -/
namespace ChenLin.ThresholdAssembly
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.ShortGram ChenLin.LongBoxRates ChenLin.LongRowTransfer ChenLin.LongBoxTable
open ChenLin.PathThreshold
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def shortFloor : ℕ → ℝ
  | 4 => 1189/10000
  | 5 => 131/1000
  | 6 => 1087/7500
  | 7 => 1219/7500
  | 8 => 1127/6000
  | 9 => 1073/5000
  | _ => 0

def segment (K : Kernel V) (S : ℝ) (n : ℕ) : Prop :=
  ∀ (b : Bool) (u : V → ℝ), rms (applyWord K (List.replicate n b) u) ≤ S^((n:ℝ)-P)*rms u

def hostRate (q : ℝ) : ℝ := if q≤0.23 then rate q else 0.87

private theorem in_short_band {r : Entry ℝ} (v : Bounds r) {q : ℝ} (hlq : r.lo≤q)
    {n : ℕ} (h4 : 4≤n) (hn : n<r.first) : n≤9 ∧ shortFloor n ≤ q := by
  have h9 : n≤9 := by have := v.first_le; omega
  refine ⟨h9,?_⟩
  interval_cases n
  · exact (v.band4 hn).trans hlq
  · exact (v.band5 hn).trans hlq
  · exact (v.band6 hn).trans hlq
  · exact (v.band7 hn).trans hlq
  · exact (v.band8 hn).trans hlq
  · exact (v.band9 hn).trans hlq

theorem low_row_or_short {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ∈ Set.Icc 0 0.23)
    (n : ℕ) (h4 : 4≤n) :
    segment K (rate (degreeVariance K)) n ∨ n≤9 ∧ shortFloor n ≤ degreeVariance K := by
  obtain ⟨r,_,hl,hu,hb⟩ := cover (q := degreeVariance K) (by norm_num at *; exact hq)
  by_cases hn : r.first≤n
  · left
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    intro b u
    simpa using row_bound r.real hb hc hr ⟨hl,hu⟩ b m hn u
  · exact Or.inr (in_short_band hb hl h4 (by exact lt_of_not_ge hn))

/-- Every length at least ten already satisfies the correct rate, for every
finite kernel. No short-segment certificate is used in this conclusion. -/
theorem all_long {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (n : ℕ) (hn : 10≤n) :
    segment K (hostRate (degreeVariance K)) n := by
  unfold hostRate
  split
  · rename_i hq
    have h0 : 0≤degreeVariance K := average_nonneg fun i => sq_nonneg _
    exact (low_row_or_short hc hr ⟨h0,hq⟩ n (by omega)).resolve_right (by rintro ⟨h,_⟩; omega)
  · rename_i hq
    exact fun b u => HighVarianceSegments.high_variance_segments hc hr (le_of_not_ge hq) b n (by omega) u

private theorem length_three {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) {S : ℝ} (hs : S ∈ Set.Ioc 0 1) :
    segment K S 3 := by
  have hz : (3:ℝ)-P≤0 := by linarith [constants.2.2.1]
  have hpow : 1≤S^((3:ℝ)-P) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hz
  intro b u
  exact (TripleContraction.three_contraction hc hr b u).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpow)

def FiniteEstimates : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : Kernel V),
    (∀ i j, K i j+K j i=2) → (∀ i j, K i j∈Set.Icc 0 2) →
      (∀ n, 4≤n → n≤9 → degreeVariance K ∈ Set.Icc (shortFloor n) 0.23 →
        segment K (rate (degreeVariance K)) n) ∧
      (∀ n, 4≤n → n≤7 → 0.23 < degreeVariance K → segment K 0.87 n)

theorem uniform_of_finite (hf : FiniteEstimates) : UniformSegments P := by
  apply uniform_of_positive_variance
  intro V _ _ K hr hc hq0
  obtain ⟨hlo,hhi⟩ := hf V K hc hr
  by_cases hq : degreeVariance K≤0.23
  · have hs := small_rate_range ⟨hq0.le,hq⟩
    refine ⟨_,hs,?_⟩
    intro b n hn u
    by_cases h2 : n≤2
    · exact ShortBlock.short_segments_finite hc hr ⟨hq0,hq⟩ b n (by omega) u
    by_cases h3 : n=3
    · subst n; exact length_three hc hr hs b u
    obtain h | ⟨hlt,hband⟩ := low_row_or_short hc hr ⟨hq0.le,hq⟩ n (by omega)
    · exact h b u
    · exact hlo n (by omega) hlt ⟨hband,hq⟩ b u
  · refine ⟨0.87,by norm_num,?_⟩
    intro b n hn u
    by_cases h2 : n≤2
    · exact (HighShort.high_short hc hr b n (by omega)).1 u
    by_cases h3 : n=3
    · subst n; exact length_three hc hr (by norm_num) b u
    by_cases h7 : n≤7
    · exact hhi n (by omega) h7 (not_le.mp hq) b u
    · exact HighVarianceSegments.high_variance_segments hc hr (le_of_not_ge hq) b n (by omega) u

theorem answer_of_finite (hf : FiniteEstimates) : answer := by
  have hs : (1-a)/2 ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> linarith [a_bounds.1,a_bounds.2]
  have h := uniform_of_finite hf
  have h' : 1/((1-a)/2)=P := by
    unfold P
    have hne : 1-a ≠ 0 := by linarith [a_bounds.2]
    field_simp
  have hl := liminf_lower_of_segments hs (h' ▸ h)
  exact le_antisymm liminf_upper hl

#print axioms all_long
#print axioms answer_of_finite
end
end ChenLin.ThresholdAssembly
