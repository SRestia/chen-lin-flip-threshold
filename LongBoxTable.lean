import LongBoxData

/-! Kernel-checked arithmetic and complete real-parameter coverage by 39 rows. -/
namespace ChenLin.LongBoxTable

def chain (lo hi : ℚ) : List Row → Bool
  | [] => false
  | r::rs => decide (r.lo ≤ lo) && (decide (hi ≤ r.hi) || chain r.hi hi rs)

private theorem chain_sound {q : ℝ} {hi : ℚ} (hqhi : q ≤ (hi:ℝ)) :
    ∀ {rs : List Row} {lo : ℚ}, chain lo hi rs = true → (lo:ℝ) ≤ q →
      ∃ r ∈ rs, (r.lo:ℝ) ≤ q ∧ q ≤ r.hi := by
  intro rs
  induction rs with
  | nil => simp [chain]
  | cons r rs ih =>
    intro lo h hloq
    simp only [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases hqr : q ≤ (r.hi:ℝ)
    · exact ⟨r,List.mem_cons_self,((Rat.cast_le (K:=ℝ)).2 h.1).trans hloq,hqr⟩
    · have htail := h.2.resolve_left (fun hh => hqr (hqhi.trans ((Rat.cast_le (K:=ℝ)).2 hh)))
      obtain ⟨z,hz,hzq⟩ := ih htail (le_of_not_ge hqr)
      exact ⟨z,List.mem_cons_of_mem _ hz,hzq⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : rows.all (fun r => decide (Bounds r)) = true := by decide +kernel

theorem linked : chain 0 (23/100) rows = true := by decide +kernel
theorem row_count : rows.length = 39 := by decide +kernel

theorem row_bounds {r : Row} (h : r ∈ rows) : Bounds r.real := by
  apply real_bounds
  exact of_decide_eq_true ((List.all_eq_true.mp checked) r h)

theorem cover {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) (23/100)) :
    ∃ r ∈ rows, (r.lo:ℝ) ≤ q ∧ q ≤ r.hi ∧ Bounds r.real := by
  obtain ⟨r,hm,hl,hh⟩ := chain_sound (hi:=23/100) (q:=q) (by simpa using hq.2)
    linked (by simpa using hq.1)
  exact ⟨r,hm,hl,hh,row_bounds hm⟩

#print axioms checked
#print axioms linked
#print axioms row_bounds
#print axioms cover
end ChenLin.LongBoxTable
