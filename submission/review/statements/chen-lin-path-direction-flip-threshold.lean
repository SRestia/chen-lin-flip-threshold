import Mathlib

namespace OMA.S_chen_lin_path_direction_flip_threshold

/-- A Boolean word specifies the direction of each successive path edge.
At an internal source or sink its two consecutive bits are different. -/
def flipCount : List Bool → ℕ
  | a :: b :: tail => (if a = b then 0 else 1) + flipCount (b :: tail)
  | _ => 0

/-- Repeated vertex images are allowed in a homomorphism. -/
def preserves {V : Type} (R : V → V → Prop) (w : List Bool)
    (p : Fin (w.length + 1) → V) : Prop :=
  ∀ i : Fin w.length, if w[i] then R (p i.castSucc) (p i.succ)
                      else R (p i.succ) (p i.castSucc)

/-- The homomorphism density in every finite nonempty tournament is at most
the random-tournament density for this oriented path. -/
def tournamentAntiSidorenko (w : List Bool) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (R : V → V → Prop),
    (∀ x, ¬ R x x) → (∀ x y, x ≠ y → (R x y ↔ ¬ R y x)) →
    (Nat.card {p : Fin (w.length + 1) → V // preserves R w p} : ℝ) /
      (Fintype.card V : ℝ) ^ (w.length + 1) ≤ (1 / 2 : ℝ) ^ w.length

/-- Largest budget at most n under which strictly fewer flips guarantee TAS.
Zero always qualifies. -/
noncomputable def threshold (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun m =>
    ∀ w : List Bool, w.length = n → flipCount w < m → tournamentAntiSidorenko w).sup id

/-- Problem 6.2 of Chen and Lin.
Source: https://arxiv.org/html/2609.14655v1#S6 -/
theorem main :
    Filter.liminf (fun n : ℕ => (threshold n : ℝ) / n) Filter.atTop =
      (1 - 4 / Real.pi ^ 2) / 2 := by
  sorry

end OMA.S_chen_lin_path_direction_flip_threshold
