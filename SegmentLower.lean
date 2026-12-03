import PathThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Reduction of the universal lower bound to one homogeneous-segment estimate
per host, with a common rate S for every length and both orientations. -/

namespace ChenLin.SegmentLower

open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.PathThreshold ChenLin.FlipWindow
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def applyWord (K : V → V → ℝ) : List Bool → (V → ℝ) → V → ℝ
  | [], f => f
  | b::w, f => fun i => avg fun j => step K b i j * applyWord K w f j

omit [Nonempty V] in
private theorem apply_append (K : V → V → ℝ) (u v : List Bool) (f : V → ℝ) :
    applyWord K (u++v) f = applyWord K u (applyWord K v f) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [applyWord, ih]

omit [Nonempty V] in
private theorem apply_one (K : V → V → ℝ) (w : List Bool) :
    applyWord K w (fun _ => 1) = rooted K w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [applyWord, ih, avg, rooted]

def rms (f : V → ℝ) : ℝ := Real.sqrt (avg fun i => f i * f i)

omit [Nonempty V] in
private theorem avg_nonneg {f : V → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_le_rms (f : V → ℝ) : avg f ≤ rms f := by
  have hw := avg_nonneg (f := fun i => (f i-avg f)^2) (fun _ => sq_nonneg _)
  have hp (i : V) : (f i-avg f)^2 = f i*f i + (-2*avg f)*f i + (avg f)^2 := by ring
  simp_rw [hp] at hw
  simp only [avg_add, avg_scale, avg_const] at hw
  have hn := avg_nonneg (f := fun i => f i*f i) (fun _ => mul_self_nonneg _)
  have hq := Real.sq_sqrt hn
  unfold rms
  nlinarith [Real.sqrt_nonneg (avg fun i => f i*f i)]

@[simp] private theorem rms_const_one : rms (fun _ : V => 1) = 1 := by simp [rms]

private theorem flips_pair (a b : Bool) (w : List Bool) :
    flips (a::b::w) = (if a=b then 0 else 1) + flips (b::w) := by
  cases a <;> cases b <;> norm_num [flips, directionFlips, sign]

omit [Nonempty V] in
/-- The prefix is a homogeneous run of length k. Charging one P for this run
and each subsequent change gives a single exponent, even for mixed run lengths. -/
theorem apply_runs {K : V → V → ℝ} {S P : ℝ} (hS : 0 < S)
    (hblock : ∀ (b : Bool) (k : ℕ), 0 < k → ∀ f : V → ℝ,
      rms (applyWord K (List.replicate k b) f) ≤ S^((k:ℝ)-P) * rms f)
    (w : List Bool) (b : Bool) (k : ℕ) (hk : 0<k) (f : V → ℝ) :
    rms (applyWord K (List.replicate k b ++ w) f) ≤
      S^((k:ℝ)+w.length-P*((flips (b::w):ℝ)+1)) * rms f := by
  induction w generalizing b k with
  | nil => simpa [flips, directionFlips] using hblock b k hk f
  | cons c w ih =>
    rw [flips_pair]
    by_cases hb : b=c
    · subst c
      simp only [if_true, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      have he : List.replicate k b ++ b::w = List.replicate (k+1) b ++ w := by
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      rw [he]
      convert ih b (k+1) (by omega) using 1
      push_cast
      ring_nf
    · simp only [if_neg hb, Nat.cast_add, Nat.cast_one, List.length_cons]
      rw [apply_append]
      have hi := ih c 1 (by decide)
      simp only [List.replicate_one, List.singleton_append, Nat.cast_one] at hi
      calc
        _ ≤ S^((k:ℝ)-P) * rms (applyWord K (c::w) f) := hblock b k hk _
        _ ≤ S^((k:ℝ)-P) * (S^(1+w.length-P*((flips (c::w):ℝ)+1)) * rms f) :=
          mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hS.le _)
        _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add hS]
          congr 2
          ring

def padded (R : V → V → Prop) [DecidableEq V] [DecidableRel R] (i j : V) : ℝ :=
  if i=j then 1 else 2 * indicator R i j

omit [Fintype V] [Nonempty V] in
private theorem padded_range (R : V → V → Prop) [DecidableEq V] [DecidableRel R] (i j : V) :
    padded R i j ∈ Set.Icc 0 2 := by
  simp only [padded, indicator]
  split_ifs <;> norm_num

omit [Fintype V] [Nonempty V] in
private theorem padded_comp (R : V → V → Prop) [DecidableEq V] [DecidableRel R]
    (hor : ∀ i j, i≠j → (R i j ↔ ¬R j i)) (i j : V) :
    padded R i j + padded R j i = 2 := by
  by_cases h : i=j
  · subst j; simp [padded]; norm_num
  · by_cases e : R i j
    · have he : ¬ R j i := (hor i j h).1 e
      norm_num [padded, indicator, h, Ne.symm h, e, he]
    · have he : R j i := by by_contra hn; exact e ((hor i j h).2 hn)
      norm_num [padded, indicator, h, Ne.symm h, e, he]

omit [Nonempty V] in
private theorem density_scale (W : V → V → ℝ) (c : ℝ) (w : List Bool) :
    density (fun i j => c*W i j) w = c^w.length * density W w := by
  have hr (u : List Bool) (i : V) : rooted (fun i j => c*W i j) u i = c^u.length*rooted W u i := by
    induction u generalizing i with
    | nil => simp [rooted]
    | cons b u ih =>
      have hs (i j : V) : step (fun i j => c*W i j) b i j = c*step W b i j := by
        cases b <;> simp [step]
      simp only [rooted, ih, hs, List.length_cons, pow_succ]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  simp [density, hr, ← Finset.mul_sum, mul_div_assoc]

omit [Nonempty V] in
private theorem density_mono {K L : V → V → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hKL : ∀ i j, K i j ≤ L i j) (w : List Bool) : density K w ≤ density L w := by
  have hr (u : List Bool) (i : V) : 0 ≤ rooted K u i ∧ rooted K u i ≤ rooted L u i := by
    induction u generalizing i with
    | nil => simp [rooted]
    | cons b u ih =>
      have hs (j : V) : 0 ≤ step K b i j ∧ step K b i j ≤ step L b i j := by
        cases b <;> simp [step, hK, hKL]
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hs j).1 (ih j).1) (Nat.cast_nonneg _)
      · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
          mul_le_mul (hs j).2 (ih j).2 (ih j).1 ((hs j).1.trans (hs j).2)) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hr w i).2) (Nat.cast_nonneg _)

/-- Operator-norm sufficient condition on the whole class of complete
normalized kernels. The existential rate is outside all block quantifiers. -/
def UniformSegments (P : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : V → V → ℝ), (∀ i j, K i j ∈ Set.Icc 0 2) →
    (∀ i j, K i j + K j i = 2) →
    ∃ S : ℝ, S ∈ Set.Ioc 0 1 ∧ ∀ (b : Bool) (k : ℕ), 0<k → ∀ f : V → ℝ,
      rms (applyWord K (List.replicate k b) f) ≤ S^((k:ℝ)-P)*rms f

theorem tas_of_segment_bound {P : ℝ} (hseg : UniformSegments P)
    (w : List Bool) (hcost : P*((flips w:ℝ)+1) ≤ w.length) : TAS w := by
  intro V _ _ R hloop hor
  classical
  obtain ⟨S,hS,hblock⟩ := hseg V (padded R) (padded_range R) (padded_comp R hor)
  have hdom : 2^w.length * density (indicator R) w ≤ density (padded R) w := by
    rw [← density_scale]
    apply density_mono
    · intro i j
      simp [indicator]
      split_ifs <;> norm_num
    · intro i j
      by_cases he : i=j
      · subst j; simp [padded, indicator, hloop]
      · simp [padded, he]
  rw [← density_indicator_eq_homDensity]
  have hb : density (padded R) w ≤ 1 := by
    cases w with
    | nil => simp [density, rooted]
    | cons b w =>
      have hh := apply_runs hS.1 hblock w b 1 (by decide) (fun _ => 1)
      simp only [List.replicate_one, List.singleton_append, apply_one, rms_const_one, mul_one,
        Nat.cast_one] at hh
      have hc : 0 ≤ 1 + (w.length:ℝ) - P*((flips (b::w):ℝ)+1) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hcost
        linarith
      exact (avg_le_rms _).trans (hh.trans (Real.rpow_le_one hS.1.le hS.2 hc))
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  linarith

theorem liminf_lower_of_segments {s : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (hseg : UniformSegments (1/s)) : s ≤ Filter.liminf ratio Filter.atTop := by
  apply lower_of_budget ⟨hs.1.le,hs.2⟩
  intro w hw
  apply tas_of_segment_bound hseg
  rw [one_div_mul_eq_div, div_le_iff₀ hs.1]
  linarith

#print axioms tas_of_segment_bound
#print axioms liminf_lower_of_segments
end
end ChenLin.SegmentLower



