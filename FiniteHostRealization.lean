import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite path densities for probabilities in [0,1]. Every position on the path
is sampled with replacement. A direction of true uses the displayed kernel. -/

namespace ChenLin.FiniteHost

noncomputable section
open scoped BigOperators
variable {V : Type*} [Fintype V] [Nonempty V]

def step (W : V → V → ℝ) (b : Bool) (i j : V) : ℝ := if b then W i j else W j i

def rooted (W : V → V → ℝ) : List Bool → V → ℝ
  | [], _ => 1
  | b :: w, i => (∑ j, step W b i j * rooted W w j) / Fintype.card V

def density (W : V → V → ℝ) (w : List Bool) : ℝ :=
  (∑ i, rooted W w i) / Fintype.card V

def weight (W : V → V → ℝ) (w : List Bool) (p : Fin (w.length+1) → V) : ℝ :=
  ∏ i : Fin w.length, step W w[i] (p i.castSucc) (p i.succ)

omit [Fintype V] [Nonempty V] in
private theorem step_bounds {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (b : Bool) (i j : V) : step W b i j ∈ Set.Icc 0 1 := by
  cases b <;> simp [step, hW]

theorem rooted_bounds {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (w : List Bool) (i : V) : rooted W w i ∈ Set.Icc 0 1 := by
  induction w generalizing i with
  | nil => simp [rooted]
  | cons b w ih =>
    have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (step_bounds hW b i j).1 (ih j).1) hc.le
    · apply (div_le_iff₀ hc).2
      calc
        _ ≤ ∑ j : V, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          mul_le_one₀ (step_bounds hW b i j).2 (ih j).1 (ih j).2
        _ = _ := by simp

/-- Each added path edge costs at most the sup-norm error of the arc probabilities. -/
theorem rooted_lipschitz {W U : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (hU : ∀ i j, U i j ∈ Set.Icc 0 1) {ε : ℝ} (he : ∀ i j, |W i j - U i j| ≤ ε)
    (w : List Bool) (i : V) : |rooted W w i - rooted U w i| ≤ w.length * ε := by
  induction w generalizing i with
  | nil => simp [rooted]
  | cons b w ih =>
    have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hs (i j : V) : |step W b i j - step U b i j| ≤ ε := by
      cases b <;> simp [step, he]
    have ht (j : V) : |step W b i j * rooted W w j - step U b i j * rooted U w j| ≤
        ε + w.length * ε := by
      calc
        _ = |(step W b i j - step U b i j) * rooted W w j +
               step U b i j * (rooted W w j - rooted U w j)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (rooted_bounds hW w j).1,
            abs_of_nonneg (step_bounds hU b i j).1]
          exact add_le_add
            ((mul_le_of_le_one_right (abs_nonneg _) (rooted_bounds hW w j).2).trans (hs i j))
            ((mul_le_of_le_one_left (abs_nonneg _) (step_bounds hU b i j).2).trans (ih j))
    simp only [rooted, ← sub_div, abs_div, abs_of_pos hc, ← Finset.sum_sub_distrib]
    apply (div_le_iff₀ hc).2
    calc
      _ ≤ ∑ j : V, |step W b i j * rooted W w j - step U b i j * rooted U w j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : V, (ε + w.length * ε) := Finset.sum_le_sum fun j _ => ht j
      _ = _ := by simp; ring

theorem density_lipschitz {W U : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (hU : ∀ i j, U i j ∈ Set.Icc 0 1) {ε : ℝ} (he : ∀ i j, |W i j - U i j| ≤ ε)
    (w : List Bool) : |density W w - density U w| ≤ w.length * ε := by
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [density, ← sub_div, abs_div, abs_of_pos hc, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ j : V, |rooted W w j - rooted U w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : V, (w.length * ε) := Finset.sum_le_sum fun j _ => rooted_lipschitz hW hU he w j
    _ = _ := by simp; ring

/-- Every vertex of a type has the same sum into every type, in both directions.
The block matrix of arc frequencies therefore counts the same paths exactly. -/
theorem rooted_equitable {F : Type*} [Fintype F] [Nonempty F]
    (A : (V × F) → (V × F) → ℝ) (W : V → V → ℝ)
    (h : ∀ b i a j, (∑ d : F, step A b (i,a) (j,d)) = Fintype.card F * step W b i j)
    (w : List Bool) (i : V) (a : F) : rooted A w (i,a) = rooted W w i := by
  induction w generalizing i a with
  | nil => rfl
  | cons b w ih =>
    simp only [rooted, Fintype.sum_prod_type, ih, ← Finset.sum_mul, h, mul_assoc,
      ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
    have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem density_equitable {F : Type*} [Fintype F] [Nonempty F]
    (A : (V × F) → (V × F) → ℝ) (W : V → V → ℝ)
    (h : ∀ b i a j, (∑ d : F, step A b (i,a) (j,d)) = Fintype.card F * step W b i j)
    (w : List Bool) : density A w = density W w := by
  simp only [density, Fintype.sum_prod_type, rooted_equitable A W h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Nonempty V] in
private theorem sum_tapes {k : ℕ} (f : (Fin (k+1) → V) → ℝ) :
    (∑ p, f p) = ∑ j : V, ∑ p : Fin k → V, f (Fin.cons j p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype V] [Nonempty V] in
private theorem weight_cons (W : V → V → ℝ) (b : Bool) (w : List Bool)
    (i j : V) (p : Fin w.length → V) :
    weight W (b :: w) (Fin.cons i (Fin.cons j p)) =
      step W b i j * weight W w (Fin.cons j p) := by
  unfold weight
  let tape : Fin (w.length+1+1) → V := Fin.cons i (Fin.cons j p)
  let f (k : Fin (w.length+1)) := step W (b::w)[k.val] (tape k.castSucc) (tape k.succ)
  change (∏ k, f k) = _
  rw [Fin.prod_univ_succ f]
  simp [f, tape]

/-- Counting over the actual unrestricted path-vertex maps gives the same
rooted profile as the transfer recursion. -/
theorem rooted_count (W : V → V → ℝ) (w : List Bool) (i : V) :
    rooted W w i * (Fintype.card V : ℝ)^w.length =
      ∑ p : Fin w.length → V, weight W w (Fin.cons i p) := by
  induction w generalizing i with
  | nil => simp [rooted, weight]
  | cons b w ih =>
    erw [sum_tapes (k := w.length) (fun p => weight W (b::w) (Fin.cons i p))]
    simp only [weight_cons, ← Finset.mul_sum, ← ih, rooted, List.length_cons, pow_succ]
    simp_rw [← mul_assoc (step W b i _) (rooted W w _) _]
    rw [← Finset.sum_mul]
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem density_count (W : V → V → ℝ) (w : List Bool) :
    density W w = (∑ p : Fin (w.length+1) → V, weight W w p) /
      (Fintype.card V : ℝ)^(w.length+1) := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_tapes, ← Finset.sum_congr rfl (fun i _ => rooted_count W w i), ← Finset.sum_mul,
    pow_succ, density]
  field_simp

def ArcPreserving (R : V → V → Prop) (w : List Bool) (p : Fin (w.length+1) → V) : Prop :=
  ∀ i : Fin w.length, if w[i] then R (p i.castSucc) (p i.succ)
                      else R (p i.succ) (p i.castSucc)

def indicator (R : V → V → Prop) [DecidableRel R] : V → V → ℝ :=
  fun i j => if R i j then 1 else 0

/-- Comparison to the count used in the definition of tournament anti-Sidorenko.
Repeated images are allowed. -/
theorem density_indicator_eq_homDensity (R : V → V → Prop) [DecidableRel R] (w : List Bool) :
    density (indicator R) w =
      (Nat.card {p : Fin (w.length+1) → V // ArcPreserving R w p} : ℝ) /
      (Fintype.card V : ℝ)^(w.length+1) := by
  classical
  rw [density_count]
  congr 1
  have hwt (p : Fin (w.length+1) → V) :
      weight (indicator R) w p = if ArcPreserving R w p then 1 else 0 := by
    unfold weight
    by_cases h : ArcPreserving R w p
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      specialize h i
      cases hdir : w[i] <;> simp_all [step, indicator]
    · rw [if_neg h]
      change ¬ ∀ i : Fin w.length, _ at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hdir : w[i] <;> simp_all [step, indicator]
  simp only [hwt, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

#print axioms density_indicator_eq_homDensity
#print axioms density_equitable
#print axioms density_lipschitz

section Cyclic

variable [LinearOrder V]

abbrev Fiber (m : ℕ) := Fin (2*m+1)

def allowed (m : ℕ) (k : V → V → ℕ) (i j : V) (d : Fiber m) : Prop :=
  if i < j then d.val < k i j
  else if j < i then ¬ ((-d).val < k j i)
  else 0 < d.val ∧ d.val ≤ m

def arc (m : ℕ) (k : V → V → ℕ) (x y : V × Fiber m) : Prop :=
  allowed m k x.1 y.1 (y.2-x.2)

omit [Fintype V] [Nonempty V] in
theorem arc_loopless (m : ℕ) (k : V → V → ℕ) (x : V × Fiber m) : ¬ arc m k x x := by
  simp [arc, allowed]

omit [Fintype V] [Nonempty V] in
theorem arc_reverse (m : ℕ) (k : V → V → ℕ) {x y : V × Fiber m} (hxy : x ≠ y) :
    arc m k x y ↔ ¬ arc m k y x := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [arc, allowed, h, not_lt.mpr h.le]
  · have hn : b-a ≠ 0 := by
      intro hh
      have := sub_eq_zero.mp hh
      apply hxy
      simp [this]
    have hv := Fin.val_ne_zero_iff.mpr hn
    have hb := (b-a).isLt
    have hr : a-b = -(b-a) := by abel
    simp only [arc, allowed, lt_self_iff_false, ↓reduceIte, hr, Fin.val_neg, if_neg hn,
      ]
    omega
  · simp [arc, allowed, h, not_lt.mpr h.le]

def bit (m : ℕ) (k : V → V → ℕ) (i j : V) (d : Fiber m) : ℝ := by
  classical
  exact if allowed m k i j d then 1 else 0

def cyclicKernel (m : ℕ) (k : V → V → ℕ) (x y : V × Fiber m) : ℝ :=
  bit m k x.1 y.1 (y.2-x.2)

def quotient (m : ℕ) (k : V → V → ℕ) (i j : V) : ℝ :=
  (∑ d, bit m k i j d) / (2*m+1 : ℕ)

omit [Fintype V] [Nonempty V] in
theorem cyclic_equitable (m : ℕ) (k : V → V → ℕ) (b : Bool) (i : V)
    (a : Fiber m) (j : V) :
    (∑ d : Fiber m, step (cyclicKernel m k) b (i,a) (j,d)) =
      Fintype.card (Fiber m) * step (quotient m k) b i j := by
  have hc : (2*(m : ℝ)+1) ≠ 0 := by positivity
  cases b
  · change (∑ d, bit m k j i (a-d)) = _
    change (∑ d, bit m k j i ((Equiv.subLeft a) d)) = _
    rw [(Equiv.subLeft a).sum_comp (bit m k j i)]
    simp [step, quotient, Fiber]
    field_simp
  · change (∑ d, bit m k i j (d-a)) = _
    change (∑ d, bit m k i j ((Equiv.subRight a) d)) = _
    rw [(Equiv.subRight a).sum_comp (bit m k i j)]
    simp [step, quotient, Fiber]
    field_simp

theorem cyclic_density (m : ℕ) (k : V → V → ℕ) (w : List Bool) :
    density (cyclicKernel m k) w = density (quotient m k) w :=
  density_equitable _ _ (cyclic_equitable m k) w

private theorem count_lt (m k : ℕ) (hk : k ≤ 2*m+1) :
    (∑ d : Fiber m, if d.val < k then (1 : ℝ) else 0) = k := by
  by_cases h : k < 2*m+1
  · let e : Fiber m := ⟨k,h⟩
    have hf : (Finset.univ.filter fun d : Fiber m => d.val < k) = Finset.Iio e := by
      ext d
      simp [e, Fin.lt_def]
    rw [Finset.sum_boole, hf, Fin.card_Iio]
  · have hk' : k = 2*m+1 := by omega
    subst k
    simp only [if_pos (Fin.isLt _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]

private theorem count_diag (m : ℕ) :
    (∑ d : Fiber m, if 0 < d.val ∧ d.val ≤ m then (1 : ℝ) else 0) = m := by
  have hp (d : Fiber m) :
      (if 0 < d.val ∧ d.val ≤ m then (1 : ℝ) else 0) =
        (if d.val < m+1 then 1 else 0) - (if d.val < 1 then 1 else 0) := by
    split_ifs <;> norm_num <;> omega
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, count_lt m (m+1) (by omega), count_lt m 1 (by omega)]
  push_cast
  ring

private theorem count_ge_neg (m k : ℕ) (hk : k ≤ 2*m+1) :
    (∑ d : Fiber m, if ¬ ((-d).val < k) then (1 : ℝ) else 0) = (2*m+1 : ℕ) - (k : ℝ) := by
  have hp (d : Fiber m) :
      (if ¬ ((-d).val < k) then (1 : ℝ) else 0) =
        1 - (if (-d).val < k then 1 else 0) := by split_ifs <;> norm_num
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  have hn := Equiv.sum_comp (Equiv.neg (Fiber m)) (fun d : Fiber m => if d.val < k then (1 : ℝ) else 0)
  change (∑ d : Fiber m, if (-d).val < k then (1 : ℝ) else 0) = _ at hn
  rw [hn, count_lt m k hk]
  simp [Fiber]

omit [Fintype V] [Nonempty V] in
private theorem quotient_formula (m : ℕ) (k : V → V → ℕ) (hk : ∀ i j, k i j ≤ 2*m+1)
    (i j : V) : quotient m k i j =
    (if i < j then (k i j : ℝ) else if j < i then (2*m+1 : ℕ) - (k j i : ℝ) else (m : ℝ)) /
      (2*m+1 : ℕ) := by
  classical
  unfold quotient
  congr 1
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [bit, allowed, if_pos h] using (count_lt m (k i j) (hk i j))
  · simpa only [bit, allowed, lt_self_iff_false, if_false] using count_diag m
  · simpa only [bit, allowed, if_neg (not_lt.mpr h.le), if_pos h] using
      (count_ge_neg m (k j i) (hk j i))

def cutoff (W : V → V → ℝ) (m : ℕ) (i j : V) : ℕ := ⌊(2*m+1 : ℕ) * W i j⌋₊

omit [Fintype V] [Nonempty V] [LinearOrder V] in
private theorem cutoff_bounds {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (m : ℕ) (i j : V) :
    (cutoff W m i j : ℝ) ≤ (2*m+1 : ℕ) * W i j ∧
    (2*m+1 : ℕ) * W i j < (cutoff W m i j : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) (hW i j).1), Nat.lt_floor_add_one _⟩

omit [Fintype V] [Nonempty V] in
private theorem quotient_bounds (m : ℕ) (k : V → V → ℕ) (i j : V) :
    quotient m k i j ∈ Set.Icc 0 1 := by
  classical
  have h0 (d : Fiber m) : 0 ≤ bit m k i j d := by simp [bit]; split_ifs <;> norm_num
  have h1 (d : Fiber m) : bit m k i j d ≤ 1 := by simp [bit]; split_ifs <;> norm_num
  have hc : (0 : ℝ) < (2*m+1 : ℕ) := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun d _ => h0 d) hc.le
  · apply (div_le_iff₀ hc).2
    calc
      _ ≤ ∑ _d : Fiber m, (1 : ℝ) := Finset.sum_le_sum fun d _ => h1 d
      _ = _ := by simp [Fiber]

omit [Fintype V] [Nonempty V] in
theorem rounding_error {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (hcomp : ∀ i j, W i j + W j i = 1) (m : ℕ) (i j : V) :
    |quotient m (cutoff W m) i j - W i j| ≤ 1 / (2*m+1 : ℕ) := by
  let M : ℝ := (2*m+1 : ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hk (x y : V) : cutoff W m x y ≤ 2*m+1 := by
    exact_mod_cast (cutoff_bounds hW m x y).1.trans (mul_le_of_le_one_right hM.le (hW x y).2)
  rw [quotient_formula _ _ hk, abs_le]
  have hd := cutoff_bounds hW m i j
  have hr := cutoff_bounds hW m j i
  have hs : M * W i j + M * W j i = M := by rw [← mul_add, hcomp, mul_one]
  change (cutoff W m i j : ℝ) ≤ M * W i j ∧ M * W i j < _ at hd
  change (cutoff W m j i : ℝ) ≤ M * W j i ∧ M * W j i < _ at hr
  rw [← show M = ((2*m+1 : ℕ) : ℝ) from rfl]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [if_pos h]
    constructor <;> field_simp <;> nlinarith
  · simp only [lt_self_iff_false, if_false]
    have hh : M = 2*(m : ℝ)+1 := by simp [M]
    constructor <;> field_simp <;> nlinarith
  · simp only [if_neg (not_lt.mpr h.le), if_pos h]
    constructor <;> field_simp <;> nlinarith

/-- Densities of every oriented path are approximated by an ordinary finite
tournament with an explicit error bound. The host is the same for all words. -/
theorem realized_error {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (hcomp : ∀ i j, W i j + W j i = 1) (m : ℕ) (w : List Bool) :
    |density (cyclicKernel m (cutoff W m)) w - density W w| ≤ w.length / (2*m+1 : ℕ) := by
  rw [cyclic_density]
  simpa [div_eq_mul_inv] using
    density_lipschitz (quotient_bounds m (cutoff W m)) hW (rounding_error hW hcomp m) w

/-- The hypothesis uses arbitrary real arc probabilities. The conclusion
counts genuine homomorphisms to an explicitly specified loopless tournament. -/
theorem strict_finite_witness {W : V → V → ℝ} (hW : ∀ i j, W i j ∈ Set.Icc 0 1)
    (hcomp : ∀ i j, W i j + W j i = 1) (w : List Bool) {target : ℝ}
    (hgap : target < density W w) :
    ∃ m : ℕ, let R := arc m (cutoff W m)
      (∀ x, ¬ R x x) ∧ (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      target < (Nat.card {p : Fin (w.length+1) → V × Fiber m // ArcPreserving R w p} : ℝ) /
        (Fintype.card (V × Fiber m) : ℝ)^(w.length+1) := by
  classical
  let gap := density W w - target
  have hg : 0 < gap := sub_pos.mpr hgap
  obtain ⟨m, hm⟩ := exists_nat_gt ((w.length : ℝ) / gap)
  refine ⟨m, arc_loopless _ _, fun _ _ h => arc_reverse _ _ h, ?_⟩
  rw [← density_indicator_eq_homDensity]
  have hI : indicator (arc m (cutoff W m)) = cyclicKernel m (cutoff W m) := by
    funext x y
    by_cases h : allowed m (cutoff W m) x.1 y.1 (y.2-x.2) <;>
      simp [indicator, cyclicKernel, bit, arc, h]
  rw [hI]
  have hc : (0 : ℝ) < (2*m+1 : ℕ) := by positivity
  have hg' : (w.length : ℝ)/(2*m+1 : ℕ) < gap := by
    apply (div_lt_iff₀ hc).2
    have hlt := (div_lt_iff₀ hg).1 hm
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hg.le]
  have hh := (abs_le.mp (realized_error hW hcomp m w)).1
  dsimp [gap] at hg'
  linarith

#print axioms realized_error
#print axioms strict_finite_witness

end Cyclic


end
end ChenLin.FiniteHost





