import Mathlib

/-! Closed rational intervals with a kernel-checkable expression evaluator.
A successful evaluation bounds every real point in the input boxes. -/
namespace ChenLin.RationalBox

structure Box where
  lo : ℚ
  hi : ℚ
deriving Repr, DecidableEq

def Box.Has (I : Box) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤I.hi

def point (c : ℚ) : Box := ⟨c,c⟩
instance : OfNat Box n := ⟨point n⟩

instance : Add Box := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
instance : Neg Box := ⟨fun x => ⟨-x.hi,-x.lo⟩⟩
def cornerLo (x y : Box) := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
def cornerHi (x y : Box) := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
instance : Mul Box := ⟨fun x y => ⟨cornerLo x y,cornerHi x y⟩⟩

theorem has_point (c : ℚ) : (point c).Has c := ⟨le_rfl,le_rfl⟩
theorem has_add {X Y : Box} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X+Y).Has (x+y) := by
  change (↑(X.lo+Y.lo):ℝ)≤x+y ∧ x+y≤↑(X.hi+Y.hi)
  exact_mod_cast And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem has_neg {X : Box} {x : ℝ} (hx : X.Has x) : (-X).Has (-x) := by
  change (↑(-X.hi):ℝ) ≤ -x ∧ -x ≤ ↑(-X.lo)
  simpa only [Rat.cast_neg,neg_le_neg_iff] using And.intro hx.2 hx.1

private theorem corners {a b c d x y : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have l (k : ℝ) : min (k*c) (k*d)≤k*y ∧ k*y ≤ max (k*c) (k*d) := by
    rcases le_total 0 k with h|h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans (le_max_left _ _)⟩
  rcases le_total 0 y with h|h
  · exact ⟨((min_le_left _ _).trans (l a).1).trans (mul_le_mul_of_nonneg_right hx.1 h),
      ((mul_le_mul_of_nonneg_right hx.2 h).trans (l b).2).trans (le_max_right _ _)⟩
  · exact ⟨((min_le_right _ _).trans (l b).1).trans (mul_le_mul_of_nonpos_right hx.2 h),
      ((mul_le_mul_of_nonpos_right hx.1 h).trans (l a).2).trans (le_max_left _ _)⟩

theorem has_mul {X Y : Box} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X*Y).Has (x*y) := by
  unfold Box.Has
  change (cornerLo X Y:ℝ)≤x*y ∧ x*y≤(cornerHi X Y:ℝ)
  simpa only [cornerLo,cornerHi,Rat.cast_min,Rat.cast_max,Rat.cast_mul] using corners hx hy

inductive Expr where
  | var : ℕ → Expr
  | lit : ℚ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
deriving Repr, DecidableEq

namespace Expr
instance : OfNat Expr n := ⟨lit n⟩
instance : Add Expr := ⟨add⟩
instance : Neg Expr := ⟨neg⟩
instance : Sub Expr := ⟨fun x y => add x (neg y)⟩
instance : Mul Expr := ⟨mul⟩
def powN (x : Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => x*powN x n
instance : Pow Expr ℕ := ⟨powN⟩

def real (v : ℕ → ℝ) : Expr → ℝ
  | var i => v i
  | lit c => c
  | add x y => real v x+real v y
  | mul x y => real v x*real v y
  | neg x => -(real v x)

def box (v : ℕ → Box) : Expr → Box
  | var i => v i
  | lit c => point c
  | add x y => box v x+box v y
  | mul x y => box v x*box v y
  | neg x => -(box v x)

theorem contains {v : ℕ → ℝ} {I : ℕ → Box} (h : ∀ i,(I i).Has (v i)) (e : Expr) :
    (box I e).Has (real v e) := by
  induction e with
  | var i => exact h i
  | lit c => exact has_point _
  | add x y hx hy => exact has_add hx hy
  | mul x y hx hy => exact has_mul hx hy
  | neg x hx => exact has_neg hx

theorem nonnegative {v : ℕ → ℝ} {I : ℕ → Box} (h : ∀ i,(I i).Has (v i)) (e : Expr)
    (hc : 0≤(box I e).lo) : 0≤real v e := by
  exact (by exact_mod_cast hc : (0:ℝ)≤(box I e).lo).trans (contains h e).1

@[simp] theorem real_var (v : ℕ → ℝ) (i : ℕ) : real v (var i)=v i := rfl
@[simp] theorem real_lit (v : ℕ → ℝ) (r : ℚ) : real v (lit r)=r := rfl
@[simp] theorem real_num (v : ℕ → ℝ) (n : ℕ) : real v (OfNat.ofNat n)=n := by change ((n:ℚ):ℝ) = n; norm_num
@[simp] theorem real_add (v : ℕ → ℝ) (x y : Expr) : real v (x+y)=real v x+real v y := rfl
@[simp] theorem real_sub (v : ℕ → ℝ) (x y : Expr) : real v (x-y)=real v x-real v y := by rfl
@[simp] theorem real_mul (v : ℕ → ℝ) (x y : Expr) : real v (x*y)=real v x*real v y := rfl
@[simp] theorem real_neg (v : ℕ → ℝ) (x : Expr) : real v (-x)= -real v x := rfl
@[simp] theorem real_pow (v : ℕ → ℝ) (x : Expr) (n : ℕ) : real v (x^n)=real v x^n := by
  induction n with
  | zero => change ((1:ℚ):ℝ)=_; norm_num
  | succ n ih => change real v (x*(x^n)) = _; rw [real_mul,ih,pow_succ'] 
end Expr
end ChenLin.RationalBox


