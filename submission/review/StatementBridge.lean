import OMAStatements.S_chen_lin_path_direction_flip_threshold
import PathThreshold

namespace ChenLin.StatementBridge
open OMA.S_chen_lin_path_direction_flip_threshold
open ChenLin.PathThreshold ChenLin.FiniteMode ChenLin.FlipWindow

private theorem flip_agrees : ∀ w, flipCount w = flips w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    change (if a=b then 0 else 1) + flipCount (b::w) =
      (if sign a=sign b then 0 else 1) + flips (b::w)
    rw [flip_agrees (b::w)]
    cases a <;> cases b <;> norm_num [sign]

/-- Both independent definitions give the same finite maximum for every
length, including zero, before passage to a limit. -/
theorem threshold_agrees (n : ℕ) : threshold n = f n := by
  classical
  simp only [threshold, f, Finset.max'_eq_sup', Finset.sup'_eq_sup, budgets, flip_agrees]
  rfl

theorem transfer (h : answer) : type_of% @OMA.S_chen_lin_path_direction_flip_threshold.main := by
  have he : (fun n : ℕ => (threshold n : ℝ) / n) = ChenLin.PathThreshold.ratio := by
    funext n
    exact congrArg (fun x : ℕ => (x : ℝ) / n) (threshold_agrees n)
  rw [he]
  exact h

#print axioms transfer
end ChenLin.StatementBridge
