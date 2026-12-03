import SegmentLower

/-! The zero-variance case of the lower bound. On a regular finite tournament
kernel both forward and reverse transfers contract the uniform mean-square norm. -/

namespace ChenLin.SegmentLower

open ChenLin.FiniteHost ChenLin.FiniteMode
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem average_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

omit [Nonempty V] in
theorem average_mono {f g : V → ℝ} (h : ∀x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

omit [Nonempty V] in
theorem average_swap (f : V → V → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- The transpose of a regular complete kernel is regular. -/
theorem step_regular {K : V → V → ℝ} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i, avg (K i) = 1) (b : Bool) (i : V) : avg (step K b i) = 1 := by
  cases b
  · have hsum : avg (fun j => K i j + K j i) = 2 := by simp_rw [hc]; exact avg_const _
    rw [avg_add, hr] at hsum
    change avg (fun j => K j i) = 1
    linarith
  · exact hr i

omit [Nonempty V] in
/-- Weighted variance gives the pointwise Jensen inequality used at every row. -/
private theorem weighted_square (W f : V → ℝ) (hW : ∀ i, 0 ≤ W i) (hn : avg W = 1) :
    (avg (fun i => W i * f i))^2 ≤ avg (fun i => W i * (f i)^2) := by
  let a := avg (fun i => W i*f i)
  have h := average_nonneg (f := fun i => W i * (f i-a)^2)
    (fun i => mul_nonneg (hW i) (sq_nonneg _))
  have hp (i : V) : W i * (f i-a)^2 =
      W i*(f i)^2 + (-2*a)*(W i*f i) + a^2*W i := by ring
  simp_rw [hp] at h
  simp only [avg_add, avg_scale, hn, mul_one] at h
  change a^2 ≤ _
  change 0 ≤ _ + (-2*a)*a + a^2 at h
  linarith

theorem regular_contraction {K : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hc : ∀ i j, K i j + K j i = 2) (hr : ∀ i, avg (K i) = 1)
    (b : Bool) (f : V → ℝ) : rms (applyWord K [b] f) ≤ rms f := by
  apply Real.sqrt_le_sqrt
  have hlin (i : V) : avg (fun j => step K b i j * f j) ^ 2 ≤
      avg (fun j => step K b i j * (f j)^2) := by
    apply weighted_square
    · intro j
      cases b <;> simp [step, hK]
    · exact step_regular hc hr b i
  have hcol (j : V) : avg (fun i => step K b i j) = 1 := by
    cases b
    · exact hr j
    · exact step_regular hc hr false j
  change avg (fun i => (avg (fun j => step K b i j * f j))*(avg (fun j => step K b i j * f j))) ≤ _
  simp_rw [← sq]
  calc
    _ ≤ avg (fun i => avg (fun j => step K b i j * (f j)^2)) := average_mono hlin
    _ = avg (fun j => avg (fun i => step K b i j * (f j)^2)) := average_swap _
    _ = avg (fun j => (f j)^2) := by
      apply congrArg avg
      funext j
      simp_rw [mul_comm (step K b _ j), avg_scale, hcol, mul_one]

/-- The S=1 choice is valid uniformly in t, the direction, and the input.
In fact every mixed word is already a contraction. -/
theorem regular_word_contraction {K : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hc : ∀ i j, K i j + K j i = 2) (hr : ∀ i, avg (K i) = 1)
    (w : List Bool) (f : V → ℝ) : rms (applyWord K w f) ≤ rms f := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => exact (regular_contraction hK hc hr b (applyWord K w f)).trans ih

def degreeVariance (K : V → V → ℝ) : ℝ := avg (fun i => (avg (K i)-1)^2)

theorem zero_variance_iff (K : V → V → ℝ) : degreeVariance K = 0 ↔ ∀ i, avg (K i) = 1 := by
  constructor
  · intro h i
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change (∑ j, (avg (K j)-1)^2) / (Fintype.card V : ℝ) = 0 at h
    have hs := (div_eq_zero_iff.mp h).resolve_right hc
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (avg (K j)-1))).mp hs i (Finset.mem_univ i)
    nlinarith [sq_nonneg (avg (K i)-1)]
  · intro h; simp [degreeVariance, h]

/-- Removing the zero-variance branch leaves only genuinely irregular hosts
in the segment estimate. -/
theorem uniform_of_positive_variance {P : ℝ}
    (h : ∀ (V : Type) [Fintype V] [Nonempty V] (K : V → V → ℝ),
      (∀ i j, K i j ∈ Set.Icc 0 2) → (∀ i j, K i j + K j i = 2) →
      0 < degreeVariance K →
      ∃ S : ℝ, S ∈ Set.Ioc 0 1 ∧ ∀ (b : Bool) (k : ℕ), 0<k → ∀ f : V → ℝ,
        rms (applyWord K (List.replicate k b) f) ≤ S^((k:ℝ)-P)*rms f) :
    UniformSegments P := by
  intro V _ _ K hK hc
  rcases eq_or_lt_of_le (average_nonneg (f := fun i => (avg (K i)-1)^2) (fun i => sq_nonneg _)) with hz | hp
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun b k _ f => ?_⟩
    simp only [Real.one_rpow, one_mul]
    exact regular_word_contraction (fun i j => (hK i j).1) hc ((zero_variance_iff K).1 hz.symm) _ f
  · exact h V K hK hc hp

private def triple (f : V → V → V → ℝ) : ℝ :=
  avg fun x => avg fun y => avg fun z => f x y z

omit [Nonempty V] in
private theorem triple_cycle (f : V → V → V → ℝ) :
    triple (fun x y z => f y z x) = triple f := by
  unfold triple
  rw [average_swap (fun x y => avg fun z => f y z x)]
  apply congrArg avg
  funext y
  exact average_swap (fun x z => f y z x)

omit [Nonempty V] in
private theorem triple_add (f g : V → V → V → ℝ) :
    triple (fun x y z => f x y z + g x y z) = triple f + triple g := by
  simp [triple]

/-- At most one vertex of an oriented triple is a source. Averaging this
pointwise polynomial inequality bounds the variance for every admissible
kernel, including triples whose types coincide. -/
theorem degreeVariance_le_third {K : V → V → ℝ}
    (hK : ∀ i j, K i j ∈ Set.Icc 0 2) (hc : ∀ i j, K i j + K j i = 2) :
    degreeVariance K ≤ 1/3 := by
  let row := fun i => avg (K i)
  let source := fun x y z => K x y * K x z
  have hrow : avg row = 1 := by
    have he : avg (fun i => avg (fun j => K i j + K j i)) = 2 := by simp_rw [hc]; simp
    simp only [avg_add, ← average_swap K] at he
    dsimp [row]
    linarith
  have hsq : triple source = avg (fun i => row i * row i) := by
    unfold triple
    apply congrArg avg
    funext i
    simp only [source, avg_scale, row]
    change avg (fun j => K i j * avg (K i)) = _
    simp_rw [mul_comm (K i _) (avg _), avg_scale]
  have hpoint (x y z : V) : source x y z + source y z x + source z x y ≤ 4 := by
    let a := K x y
    let b := K y z
    let c := K z x
    have hp := mul_nonneg (mul_nonneg (hK x y).1 (hK y z).1) (hK z x).1
    have hm := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hK x y).2) (sub_nonneg.mpr (hK y z).2))
      (sub_nonneg.mpr (hK z x).2)
    have hxy : K y x = 2-K x y := by linarith [hc x y]
    have hyz : K z y = 2-K y z := by linarith [hc y z]
    have hzx : K x z = 2-K z x := by linarith [hc z x]
    simp only [source, hxy, hyz, hzx]
    nlinarith only [hp, hm]
  have hi : triple (fun x y z => source x y z + source y z x + source z x y) ≤ 4 := by
    calc
      _ ≤ triple (fun _ _ _ : V => 4) :=
        average_mono fun x => average_mono fun y => average_mono fun z => hpoint x y z
      _ = _ := by simp [triple]
  have h2 := triple_cycle (fun x y z => source y z x)
  rw [triple_add, triple_add, h2, triple_cycle source, hsq] at hi
  have hpoly (i : V) : (row i-1)^2 = row i*row i + (-2)*row i + 1 := by ring
  change avg (fun i => (row i-1)^2) ≤ _
  simp_rw [hpoly]
  simp only [avg_add, avg_scale, hrow, mul_one, avg_const]
  linarith

#print axioms degreeVariance_le_third
#print axioms regular_word_contraction
#print axioms uniform_of_positive_variance
end
end ChenLin.SegmentLower






