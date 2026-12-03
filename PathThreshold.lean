import FiniteModePerturbation
import TwoBlockPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! Chen and Lin's Problem 6.2. A Boolean word orients each edge of the path;
the threshold uses strictly fewer flips. Tournament arcs are irreflexive, and
the homomorphism count ranges over all assignments of the path vertices. -/

namespace ChenLin.PathThreshold
open Filter ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.FlipWindow
open scoped Topology
noncomputable section

def flips (w : List Bool) : ℕ := directionFlips (w.map sign)

def TAS (w : List Bool) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (R : V → V → Prop),
    (∀ x, ¬ R x x) → (∀ x y, x ≠ y → (R x y ↔ ¬ R y x)) →
      (Nat.card {p : Fin (w.length+1) → V // ArcPreserving R w p} : ℝ) /
        (Fintype.card V : ℝ)^(w.length+1) ≤ (1/2 : ℝ)^w.length

def budgets (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter fun m =>
    ∀ w : List Bool, w.length = n → flips w < m → TAS w

private theorem budgets_nonempty (n : ℕ) : (budgets n).Nonempty := by
  classical
  exact ⟨0, by simp [budgets]⟩

def f (n : ℕ) : ℕ := (budgets n).max' (budgets_nonempty n)

def ratio (n : ℕ) : ℝ := (f n : ℝ)/n

def answer : Prop := liminf ratio atTop = (1-4/Real.pi^2)/2

theorem f_le_length (n : ℕ) : f n ≤ n := by
  classical
  have h := (budgets n).max'_mem (budgets_nonempty n)
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

theorem f_le_flips_of_bad (w : List Bool) (h : ¬ TAS w) : f w.length ≤ flips w := by
  classical
  by_contra! hlt
  exact h ((Finset.mem_filter.mp ((budgets w.length).max'_mem (budgets_nonempty _))).2 w rfl hlt)

private theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

private theorem ratio_le_one (n : ℕ) : ratio n ≤ 1 := by
  by_cases hn : n = 0
  · simp [ratio, hn]
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).2
    simpa using (show (f n : ℝ) ≤ n by exact_mod_cast f_le_length n)

/-- A homogeneous-block estimate with one extra block yields exactly the
desired asymptotic lower bound once applied uniformly to all words. -/
theorem lower_of_budget {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (h : ∀ w : List Bool, (flips w : ℝ)+1 ≤ s*w.length → TAS w) :
    s ≤ liminf ratio atTop := by
  classical
  have hfloor (n : ℕ) : ⌊s*n⌋₊ ≤ f n := by
    apply Finset.le_max'
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have h' : (⌊s*n⌋₊ : ℝ) ≤ n := (Nat.floor_le (mul_nonneg hs.1 (Nat.cast_nonneg n))).trans
        (by simpa using mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg n))
      exact Nat.lt_succ_of_le (by exact_mod_cast h')
    · intro w hn hw
      apply h
      rw [hn]
      have h' : (flips w : ℝ)+1 ≤ (⌊s*n⌋₊ : ℝ) := by exact_mod_cast hw
      exact h'.trans (Nat.floor_le (mul_nonneg hs.1 (Nat.cast_nonneg n)))
  have hev : ∀ᶠ n : ℕ in atTop, s-1/(n:ℝ) ≤ ratio n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    have hx : (⌊s*n⌋₊ : ℝ) ≤ f n := by exact_mod_cast hfloor n
    unfold ratio
    rw [le_div_iff₀ hp]
    field_simp
    linarith [Nat.lt_floor_add_one (s*n)]
  have ht : Tendsto (fun n : ℕ => s-1/(n:ℝ)) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x:=s)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [← ht.liminf_eq]
  refine liminf_le_liminf hev ?_ ?_
  · refine ⟨s-1, ?_⟩
    change ∀ᶠ n : ℕ in atTop, s-1 ≤ s-1/(n:ℝ)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith
  · have hb : atTop.IsBoundedUnder (· ≤ ·) ratio := by
      refine ⟨1, ?_⟩
      change ∀ᶠ n : ℕ in atTop, ratio n ≤ 1
      exact Eventually.of_forall ratio_le_one
    exact hb.isCoboundedUnder_ge

private def encode (s : ℝ) : Bool := decide (s = 1)

private theorem pairs_signs (b : ℝ) (hb : b = 1 ∨ b = -1) (k : ℕ) (w : List ℝ)
    (hw : ∀ x ∈ w, x = 1 ∨ x = -1) : ∀ x ∈ pairs b k w, x = 1 ∨ x = -1 := by
  induction k with
  | zero => exact hw
  | succ k ih => simpa [pairs] using And.intro hb ih

private theorem roundtrip (m l : ℕ) : ((twoBlockWord m l).map encode).map sign = twoBlockWord m l := by
  have hh := pairs_signs (-1) (Or.inr rfl) m (pairs 1 l []) (pairs_signs 1 (Or.inl rfl) l [] (by simp))
  rw [List.map_map]
  calc
    _ = (twoBlockWord m l).map id := by
      apply List.map_congr_left
      intro x hx
      rcases hh x hx with rfl | rfl <;> norm_num [Function.comp, encode, sign]
    _ = _ := List.map_id _

private theorem scaled_bad {V : Type} [Fintype V] [Nonempty V] [LinearOrder V]
    {ω : ℝ} (D : Rotation V ω) (interior : ∀ i j, |D.base i j| < 1)
    (hy : ω^2 < 1) (m l : ℕ) (h : (1-ω^2)*(m+l:ℝ) < 2*(m:ℝ)) :
    ∀ᶠ t : ℕ in atTop, f (2*(t*m+t*l)) ≤ 2*t*m := by
  filter_upwards [eventually_twoBlock_violation ω hy m l h] with t ht
  let w := (twoBlockWord (t*m) (t*l)).map encode
  have hs : w.map sign = _ := roundtrip (t*m) (t*l)
  have hl : w.length = 2*(t*m+t*l) := by simp [w, twoBlock_length]
  have hf : flips w ≤ 2*t*m := by simpa only [flips, hs, Nat.mul_assoc] using twoBlock_flips_le (t*m) (t*l)
  have hp := D.strict_witness_of_eventually interior w (by rwa [hs])
  obtain ⟨M,R,hloop,hor,hcount⟩ := hp
  have hb : ¬ TAS w := fun tas => (not_lt_of_ge (tas _ R hloop hor)) hcount
  simpa only [hl] using (f_le_flips_of_bad w hb).trans hf

theorem upper_of_rotation {V : Type} [Fintype V] [Nonempty V] [LinearOrder V]
    {ω : ℝ} (D : Rotation V ω) (interior : ∀ i j, |D.base i j| < 1) (hy : ω^2 < 1) :
    liminf ratio atTop ≤ (1-ω^2)/2 := by
  let s := (1-ω^2)/2
  let L := liminf ratio atTop
  change L ≤ s
  by_contra! h
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; nlinarith [sq_nonneg ω]
  have hr : s < min L 1 := lt_min h hs1
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(min L 1-s))
  have hB : (0:ℝ) < N := (one_div_pos.mpr (sub_pos.mpr hr)).trans hN
  have hmargin := (div_lt_iff₀ (sub_pos.mpr hr)).1 hN
  let m := ⌊s*N⌋₊+1
  let l := N-m
  have hm : s*N < m := by simpa [m] using Nat.lt_floor_add_one (s*N)
  have hm' : (m:ℝ) < min L 1 * N := by
    have hh := Nat.floor_le (mul_nonneg hs.le hB.le)
    dsimp [m]; push_cast; nlinarith
  have hmlt : m < N := by
    have hx : (m:ℝ) < N := hm'.trans_le (by simpa using mul_le_mul_of_nonneg_right (min_le_right L 1) hB.le)
    exact_mod_cast hx
  have hsum : m+l = N := by dsimp [l]; omega
  have hsreal : (m:ℝ)+l=N := by exact_mod_cast hsum
  have hprop : (1-ω^2)*(m+l:ℝ) < 2*(m:ℝ) := by rw [hsreal]; dsimp [s] at hm; linarith
  have ht := scaled_bad D interior hy m l hprop
  have hlim : L ≤ (m:ℝ)/N := by
    change liminf ratio atTop ≤ _
    refine liminf_le_of_frequently_le ?_ ?_
    · apply frequently_atTop.2
      intro k
      obtain ⟨t, ht, ht'⟩ := (ht.and (eventually_ge_atTop (max k 1))).exists
      have hn : 0 < N := by exact_mod_cast hB
      have htp : 0 < t := by omega
      have hlow : k ≤ 2*(t*m+t*l) := by
        rw [← Nat.mul_add, hsum]
        nlinarith [Nat.le_mul_of_pos_right t hn, Nat.le_max_left k 1]
      refine ⟨_, hlow, ?_⟩
      unfold ratio
      rw [← Nat.mul_add, hsum] at ht ⊢
      have hc : (0:ℝ) < (2*(t*N) : ℕ) := by positivity
      apply (div_le_div_iff₀ hc hB).2
      have htt : (f (2*(t*N)):ℝ) ≤ 2*(t:ℝ)*m := by exact_mod_cast ht
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right htt hB.le]
    · refine ⟨0, ?_⟩
      change ∀ᶠ n : ℕ in atTop, 0 ≤ ratio n
      exact Eventually.of_forall ratio_nonneg
  have hless := hm'.trans_le (mul_le_mul_of_nonneg_right (min_le_left L 1) hB.le)
  exact (not_lt_of_ge hlim) ((div_lt_iff₀ hB).2 hless)

#print axioms lower_of_budget
#print axioms upper_of_rotation

end
end ChenLin.PathThreshold

