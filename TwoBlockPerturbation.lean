import FlipWindowCoefficient

/-! A homogeneous pair and an alternating pair have exact affine transfer laws
for the second perturbation coefficient. All estimates are uniform in both
block lengths. -/

namespace ChenLin.FlipWindow

open scoped Topology

def pairs (b : ℝ) : ℕ → List ℝ → List ℝ
  | 0, w => w
  | k + 1, w => 1 :: b :: pairs b k w

def twoBlockWord (m l : ℕ) : List ℝ := pairs (-1) m (pairs 1 l [])

private def discrepancy (ω : ℝ) (w : List ℝ) : ℝ :=
  (run ω w).2.1 - ω * (run ω w).2.2

private theorem pair_step (ω b : ℝ) (w : List ℝ) :
    (run ω (1 :: b :: w)).1 = (run ω w).1 - b * (1 + discrepancy ω w) ∧
    discrepancy ω (1 :: b :: w) = 1 - b * ω^2 * (1 + discrepancy ω w) := by
  simp [run, discrepancy]
  constructor <;> ring

private theorem transfer (ω b : ℝ) (w : List ℝ) (k : ℕ) :
    (1 + b * ω^2) * ((run ω (pairs b k w)).1 - (run ω w).1) =
      b * (discrepancy ω (pairs b k w) - discrepancy ω w - 2 * (k : ℝ)) := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs, Nat.cast_succ]
    rw [(pair_step ω b _).1, (pair_step ω b _).2]
    linarith only [ih]

private theorem bounded_pair (ω b : ℝ) (hb : |b| = 1) (hy : ω^2 < 1)
    (w : List ℝ) (hw : |discrepancy ω w| ≤ (1 + ω^2) / (1 - ω^2)) (k : ℕ) :
    |discrepancy ω (pairs b k w)| ≤ (1 + ω^2) / (1 - ω^2) := by
  let D := (1 + ω^2) / (1 - ω^2)
  have hD : 1 + ω^2 * (1 + D) = D := by
    dsimp [D]
    field_simp [ne_of_gt (sub_pos.mpr hy)]
    ring
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [pairs, (pair_step ω b _).2]
    calc
      _ ≤ |(1 : ℝ)| + |b * ω^2 * (1 + discrepancy ω (pairs b k w))| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (1 : ℝ) (-(b * ω^2 * (1 + discrepancy ω (pairs b k w))))
      _ ≤ 1 + ω^2 * (1 + D) := by
        rw [abs_one, abs_mul, abs_mul, hb, one_mul, abs_of_nonneg (sq_nonneg ω)]
        gcongr
        calc
          |1 + discrepancy ω (pairs b k w)| ≤ |(1 : ℝ)| + |discrepancy ω (pairs b k w)| := abs_add_le _ _
          _ ≤ 1 + D := by simpa [D] using add_le_add_left ih 1
      _ = _ := hD

/-- Explicit bounded error for the two-block window coefficient. -/
theorem twoBlock_lower (ω : ℝ) (hy : ω^2 < 1) (m l : ℕ) :
    2 * (m : ℝ) / (1 - ω^2) - 2 * (l : ℝ) / (1 + ω^2) -
        3 * (1 + ω^2) / (1 - ω^2)^2 ≤ windowSum ω (twoBlockWord m l) := by
  let w := pairs 1 l []
  let v := pairs (-1) m w
  let D := (1 + ω^2) / (1 - ω^2)
  have hp : 0 < 1 - ω^2 := by linarith
  have hq : 0 < 1 + ω^2 := by positivity
  have he : discrepancy ω [] = 0 := by simp [discrepancy, run]
  have h0 : |discrepancy ω []| ≤ D := by rw [he, abs_zero]; dsimp [D]; positivity
  have hw := bounded_pair ω 1 (by norm_num) hy [] h0 l
  have hv := bounded_pair ω (-1) (by norm_num) hy w hw m
  change |discrepancy ω w| ≤ D at hw
  change |discrepancy ω v| ≤ D at hv
  have tw := transfer ω 1 [] l
  have tv := transfer ω (-1) w m
  rw [he] at tw
  change (1 + 1 * ω^2) * ((run ω w).1 - 0) = _ at tw
  change (1 + -1 * ω^2) * ((run ω v).1 - (run ω w).1) = _ at tv
  simp only [one_mul, neg_one_mul, sub_zero, ← sub_eq_add_neg] at tw tv
  change (1 + ω^2) * (run ω w).1 = discrepancy ω w - 2 * (l : ℝ) at tw
  change (1 - ω^2) * ((run ω v).1 - (run ω w).1) = -(discrepancy ω v - discrepancy ω w - 2 * (m : ℝ)) at tv
  rw [← run_as_windowSum]
  change _ ≤ (run ω v).1
  have e1 : (discrepancy ω v - discrepancy ω w) / (1 - ω^2) ≤ 2 * D / (1 - ω^2) :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp hw).1, (abs_le.mp hv).2]) hp.le
  have e2 : -(discrepancy ω w) / (1 + ω^2) ≤ D / (1 - ω^2) := by
    calc
      _ ≤ D / (1 + ω^2) := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hw).1]) hq.le
      _ ≤ D / (1 - ω^2) := by
        apply div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hw) hp
        linarith [sq_nonneg ω]
  have ex : (run ω v).1 = 2 * (m : ℝ) / (1 - ω^2) - 2 * (l : ℝ) / (1 + ω^2) -
        (discrepancy ω v - discrepancy ω w) / (1 - ω^2) + discrepancy ω w / (1 + ω^2) := by
    have h₁ := (eq_div_iff hq.ne').2 (by linarith only [tw] :
      (run ω w).1 * (1 + ω^2) = discrepancy ω w - 2 * (l : ℝ))
    have h₂ := (eq_div_iff hp.ne').2 (by linarith only [tv] :
      ((run ω v).1 - (run ω w).1) * (1 - ω^2) = -(discrepancy ω v - discrepancy ω w - 2 * (m : ℝ)))
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  rw [ex]
  have eqerr : 3 * (1 + ω^2) / (1 - ω^2)^2 = 3 * (D / (1 - ω^2)) := by dsimp [D]; field_simp [hp.ne']
  rw [eqerr]
  simp only [div_eq_mul_inv] at e1 e2 ⊢
  linarith only [e1,e2]

private theorem pairs_length (b : ℝ) (w : List ℝ) (k : ℕ) :
    (pairs b k w).length = 2*k + w.length := by
  induction k with
  | zero => simp [pairs]
  | succ k ih => simp [pairs, ih]; omega

theorem twoBlock_length (m l : ℕ) : (twoBlockWord m l).length = 2*(m+l) := by
  simp [twoBlockWord, pairs_length, Nat.mul_add]

/-- Count internal vertices whose two edge signs differ. -/
noncomputable def directionFlips : List ℝ → ℕ
  | a :: b :: w => (if a = b then 0 else 1) + directionFlips (b :: w)
  | _ => 0

private theorem cons_flip_le (a : ℝ) (w : List ℝ) :
    directionFlips (a :: w) ≤ 1 + directionFlips w := by
  cases w with
  | nil => simp [directionFlips]
  | cons b w => rw [directionFlips]; split <;> omega

private theorem straight_has_no_flips (l : ℕ) :
    directionFlips (pairs 1 l []) = 0 ∧ directionFlips (1 :: pairs 1 l []) = 0 := by
  induction l with
  | zero => simp [pairs, directionFlips]
  | succ l ih => simp only [pairs, directionFlips, if_true, zero_add]; exact ⟨ih.2, ih.2⟩

theorem twoBlock_flips_le (m l : ℕ) : directionFlips (twoBlockWord m l) ≤ 2*m := by
  unfold twoBlockWord
  induction m with
  | zero => simpa only [pairs, Nat.mul_zero] using (straight_has_no_flips l).1.le
  | succ m ih =>
    change directionFlips (1 :: -1 :: _) ≤ _
    apply le_trans (cons_flip_le _ _)
    have hb := cons_flip_le (-1) (pairs (-1) m (pairs 1 l []))
    omega

/-- Every rational block proportion on the strict side of the threshold
gives violating perturbation polynomials at all sufficiently large scales. -/
theorem eventually_twoBlock_violation (ω : ℝ) (hy : ω^2 < 1) (m l : ℕ)
    (h : (1 - ω^2) * (m + l : ℝ) < 2 * (m : ℝ)) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 →
        1 < (polynomialRun ω (twoBlockWord (t*m) (t*l))).1.eval ε := by
  let a := 2 * (m : ℝ) / (1 - ω^2) - 2 * (l : ℝ) / (1 + ω^2)
  let C := 3 * (1 + ω^2) / (1 - ω^2)^2
  have hp : 0 < 1 - ω^2 := by linarith
  have hq : 0 < 1 + ω^2 := by positivity
  have ha : 0 < a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ hq hp).mpr
    linarith only [h]
  obtain ⟨T, ht⟩ := exists_nat_gt (C/a)
  filter_upwards [Filter.eventually_ge_atTop T] with t hT
  apply positive_window_strict_perturbation
  have hb := twoBlock_lower ω hy (t*m) (t*l)
  have hscale : C < (t : ℝ) * a := (div_lt_iff₀ ha).mp (lt_of_lt_of_le ht (by exact_mod_cast hT))
  apply lt_of_lt_of_le _ hb
  simp only [Nat.cast_mul]
  dsimp [C,a] at hscale
  simp only [div_eq_mul_inv] at hscale ⊢
  linarith only [hscale]

#print axioms eventually_twoBlock_violation

end ChenLin.FlipWindow

