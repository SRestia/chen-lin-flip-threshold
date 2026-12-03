import RationalBox

/-! Outward-rounded integer interval arithmetic at the scale of the original
certificate. All membership and comparison lemmas have real conclusions. -/
namespace ChenLin.DyadicBox
def S : ℤ := 68719476736
theorem Spos : 0<(S:ℝ) := by norm_num [S]
structure I where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq, Inhabited

def I.Has (X : I) (x : ℝ) := (X.lo:ℝ)≤(S:ℝ)*x ∧ (S:ℝ)*x≤X.hi

def integer (n : ℤ) : I := ⟨n*S,n*S⟩
instance : OfNat I n := ⟨integer n⟩
instance : Add I := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
instance : Neg I := ⟨fun x => ⟨-x.hi,-x.lo⟩⟩
instance : Sub I := ⟨fun x y => x+-y⟩

def rawLo (x y : I) := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
def rawHi (x y : I) := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))

instance : Mul I := ⟨fun x y => ⟨rawLo x y/S,-(-(rawHi x y)/S)⟩⟩
def powN (x : I) : ℕ → I | 0 => 1 | n+1 => x*powN x n
instance : Pow I ℕ := ⟨powN⟩
def square (x : I) := { x*x with lo := max 0 (x*x).lo }
def normSq (x : I) := { x with lo := max 0 x.lo }

def rational (a b : ℚ) : I := ⟨⌊a*S⌋,⌈b*S⌉⟩
def sqrtUpper (x : I) := (x.hi*S).toNat.sqrt+1
def sqrtI (x : I) : I := ⟨0,sqrtUpper x⟩

theorem integer_has (n : ℤ) : (integer n).Has n := by
  change (↑(n*S):ℝ)≤(S:ℝ)*n ∧ (S:ℝ)*n≤↑(n*S); push_cast; constructor <;> linarith only
theorem zero_has : (0:I).Has 0 := by change (integer 0).Has 0; simpa only [Int.cast_zero] using integer_has 0
theorem one_has : (1:I).Has 1 := by change (integer 1).Has 1; simpa only [Int.cast_one] using integer_has 1

theorem add_has {X Y : I} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X+Y).Has (x+y) := by
  change (↑(X.lo+Y.lo):ℝ)≤S*(x+y) ∧ S*(x+y)≤↑(X.hi+Y.hi)
  push_cast; rw [mul_add]; exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem neg_has {X : I} {x : ℝ} (hx : X.Has x) : (-X).Has (-x) := by
  change (↑(-X.hi):ℝ)≤S*(-x) ∧ S*(-x)≤↑(-X.lo)
  simpa only [Int.cast_neg,mul_neg,neg_le_neg_iff] using And.intro hx.2 hx.1
theorem sub_has {X Y : I} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X-Y).Has (x-y) :=
  add_has hx (neg_has hy)

private theorem floor_mul (n : ℤ) : (↑(n/S):ℝ)*(S:ℝ)≤(n:ℝ) := by
  exact_mod_cast Int.ediv_mul_le n (by decide : S≠0)

theorem mul_has {X Y : I} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X*Y).Has (x*y) := by
  have h := RationalBox.corners hx hy
  have hl : (rawLo X Y:ℝ)≤(S*x)*(S*y) := by
    simpa only [rawLo,Int.cast_min,Int.cast_mul] using h.1
  have hh : (S*x)*(S*y)≤(rawHi X Y:ℝ) := by
    simpa only [rawHi,Int.cast_max,Int.cast_mul] using h.2
  change (↑(rawLo X Y/S):ℝ) ≤ S*(x*y) ∧ S*(x*y) ≤ ↑(-(-(rawHi X Y)/S))
  have hfloor := floor_mul (rawLo X Y)
  have hceil := floor_mul (-(rawHi X Y))
  push_cast at hceil ⊢
  constructor
  · apply (mul_le_mul_iff_left₀ Spos).mp; nlinarith only [hl,hfloor]
  · apply (mul_le_mul_iff_left₀ Spos).mp; nlinarith only [hh,hceil]

theorem pow_has {X : I} {x : ℝ} (hx : X.Has x) (n : ℕ) : (X^n).Has (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_has
  | succ n ih => rw [pow_succ']; exact mul_has hx ih

theorem normSq_has {X : I} {x : ℝ} (hx : X.Has x) (h : 0≤x) : (normSq X).Has x := by
  refine ⟨?_,hx.2⟩
  change (↑(max (0:ℤ) X.lo):ℝ)≤_
  rw [Int.cast_max,Int.cast_zero]
  exact max_le (mul_nonneg Spos.le h) hx.1
theorem square_has {X : I} {x : ℝ} (hx : X.Has x) : (square X).Has (x^2) := by
  change (normSq (X*X)).Has _
  rw [sq]; exact normSq_has (mul_has hx hx) (mul_self_nonneg _)

theorem rational_has {a b : ℚ} {x : ℝ} (hx : (a:ℝ)≤x ∧ x≤b) : (rational a b).Has x := by
  unfold rational I.Has
  have hl : ((⌊a*S⌋:ℤ):ℝ)≤(a:ℝ)*(S:ℝ) := by exact_mod_cast Int.floor_le (a*S)
  have hh : (b:ℝ)*(S:ℝ)≤((⌈b*S⌉:ℤ):ℝ) := by exact_mod_cast Int.le_ceil (b*S)
  exact ⟨by nlinarith only [hl,mul_le_mul_of_nonneg_right hx.1 Spos.le],
         by nlinarith only [hh,mul_le_mul_of_nonneg_right hx.2 Spos.le]⟩

theorem sqrt_has {X : I} {x : ℝ} (hx : X.Has x) (h : 0≤x) : (sqrtI X).Has (Real.sqrt x) := by
  have hh0 : (0:ℝ)≤X.hi := (mul_nonneg Spos.le h).trans hx.2
  have hh : 0≤X.hi := by exact_mod_cast hh0
  have hn : 0≤X.hi*S := mul_nonneg hh (by decide)
  have hp := Nat.lt_succ_sqrt' (X.hi*S).toNat
  have hp' : (X.hi*S:ℤ) < ((sqrtUpper X:ℕ):ℤ)^2 := by
    rw [←Int.toNat_of_nonneg hn]
    exact_mod_cast hp
  have hp'' : (X.hi:ℝ)*(S:ℝ) ≤ ((sqrtUpper X:ℕ):ℝ)^2 := by exact_mod_cast hp'.le
  refine ⟨by change ((0:ℤ):ℝ)≤S*Real.sqrt x; rw [Int.cast_zero]; exact mul_nonneg Spos.le (Real.sqrt_nonneg _),?_⟩
  change S*Real.sqrt x≤((sqrtUpper X:ℕ):ℝ)
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow,Real.sq_sqrt h]
  nlinarith only [hp'',mul_le_mul_of_nonneg_right hx.2 Spos.le]

theorem le_of_hi_lo {X Y : I} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) (h : X.hi≤Y.lo) : x≤y := by
  apply (mul_le_mul_iff_right₀ Spos).mp
  exact hx.2.trans ((by exact_mod_cast h : (X.hi:ℝ)≤Y.lo).trans hy.1)

#print axioms mul_has
#print axioms sqrt_has
end ChenLin.DyadicBox


