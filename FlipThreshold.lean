import ThresholdAssembly
import GramFinite

/-! The exact asymptotic direction-flip threshold in Chen and Lin,
Problem 6.2, for homomorphisms into all finite nonempty tournaments. -/

namespace ChenLin.ThresholdAssembly
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower
open ChenLin.GramFinite

private theorem low_interval {n : ℕ} (h4 : 4≤n) (h9 : n≤9) :
    0 < shortFloor n ∧ (domainLo false n : ℝ) = shortFloor n := by
  interval_cases n <;> norm_num [shortFloor, domainLo, lower]

/-- Both variance ranges required by the segment argument follow from
the ten rational Gram certificates for these six lengths. -/
theorem finite_estimates : FiniteEstimates := by
  intro V _ _ K hc hr
  constructor
  · intro n h4 h9 hinterval b u
    obtain ⟨hpos,heq⟩ := low_interval h4 h9
    apply GramFinite.finite_segments hc hr false b n h4 h9 (hpos.trans_le hinterval.1)
    · exact heq.trans_le hinterval.1
    · exact hinterval.2.trans_eq (by norm_num [domainHi])
  · intro n h4 h7 hq b u
    apply GramFinite.finite_segments hc hr true b n h4 h7 (lt_trans (by norm_num) hq)
    · exact (show (domainLo true n : ℝ) = 0.23 by norm_num [domainLo]).trans_le hq.le
    · simpa [domainHi] using degreeVariance_le_third hr hc

end ChenLin.ThresholdAssembly

namespace ChenLin.PathThreshold

/-- Chen–Lin 6.2, with the strict flip budget in `f` and all finite
tournaments in `TAS`. -/
theorem exact_liminf : Filter.liminf ratio Filter.atTop = (1-4/Real.pi^2)/2 :=
  ThresholdAssembly.answer_of_finite ThresholdAssembly.finite_estimates

#print axioms exact_liminf
end ChenLin.PathThreshold
