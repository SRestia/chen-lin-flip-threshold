import Mathlib

/-! Rational endpoint arithmetic for the frozen-center coefficient certificates. -/
namespace ChenLin.FrozenBox

structure B where
  lo : ℚ
  hi : ℚ
  deriving Inhabited, Repr

namespace B
def pt (x : ℚ) : B := ⟨x,x⟩
def add (a b : B) : B := ⟨a.lo + b.lo,a.hi + b.hi⟩
def neg (a : B) : B := ⟨-a.hi,-a.lo⟩
def sub (a b : B) : B := a.add b.neg
def mul (a b : B) : B :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh)⟩
def inv (b : B) : B := ⟨1/b.hi,1/b.lo⟩
def div (a b : B) : B := a.mul b.inv
def clip (a : B) : B := ⟨max 0 a.lo,min 1 a.hi⟩
def covers (a b : B) : Bool := decide (a.lo ≤ b.lo ∧ b.hi ≤ a.hi)
def holds (a : B) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

theorem point (x : ℚ) : (pt x).holds x := by simp [holds,pt]
theorem of_covers {a b : B} {x : ℝ} (h : a.covers b = true) (hx : b.holds x) :
    a.holds x := by
  have hl := of_decide_eq_true h
  exact ⟨(Rat.cast_le.mpr hl.1).trans hx.1,hx.2.trans (Rat.cast_le.mpr hl.2)⟩
theorem add_ok {a b : B} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (a.add b).holds (x+y) := by
  simpa [holds,add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem neg_ok {a : B} {x : ℝ} (hx : a.holds x) : a.neg.holds (-x) := by
  simpa [holds,neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
theorem sub_ok {a b : B} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (a.sub b).holds (x-y) := by simpa [sub,sub_eq_add_neg] using add_ok hx (neg_ok hy)

private theorem linear_upper {x l h y c : ℝ} (hlo : l ≤ x) (hhi : x ≤ h)
    (hl : l*y ≤ c) (hh : h*y ≤ c) : x*y ≤ c := by
  rcases le_total 0 y with hy|hy
  · exact (mul_le_mul_of_nonneg_right hhi hy).trans hh
  · exact (mul_le_mul_of_nonpos_right hlo hy).trans hl
private theorem linear_lower {x l h y c : ℝ} (hlo : l ≤ x) (hhi : x ≤ h)
    (hl : c ≤ l*y) (hh : c ≤ h*y) : c ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · exact hl.trans (mul_le_mul_of_nonneg_right hlo hy)
  · exact hh.trans (mul_le_mul_of_nonpos_right hhi hy)
theorem mul_ok {a b : B} {x y : ℝ} (hx : a.holds x) (hy : b.holds y) :
    (a.mul b).holds (x*y) := by
  unfold holds mul
  push_cast
  constructor
  · apply linear_lower hx.1 hx.2
    · rw [mul_comm (a.lo : ℝ) y]
      apply linear_lower hy.1 hy.2 <;> rw [mul_comm _ (a.lo : ℝ)]
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [mul_comm (a.hi : ℝ) y]
      apply linear_lower hy.1 hy.2 <;> rw [mul_comm _ (a.hi : ℝ)]
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
  · apply linear_upper hx.1 hx.2
    · rw [mul_comm (a.lo : ℝ) y]
      apply linear_upper hy.1 hy.2 <;> rw [mul_comm _ (a.lo : ℝ)]
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [mul_comm (a.hi : ℝ) y]
      apply linear_upper hy.1 hy.2 <;> rw [mul_comm _ (a.hi : ℝ)]
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
theorem clip_ok {a : B} {x : ℝ} (ha : a.holds x) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    a.clip.holds x := by
  simpa [holds,clip] using And.intro (max_le hx.1 ha.1) (le_min hx.2 ha.2)
theorem inv_ok {b : B} {y : ℝ} (hy : b.holds y) (safe : 0<b.lo ∨ b.hi<0) :
    b.inv.holds (1/y) := by
  rcases safe with hp|hn
  · have hp' : 0<(b.lo:ℝ) := by exact_mod_cast hp
    simpa [holds,inv] using And.intro
      (one_div_le_one_div_of_le (hp'.trans_le hy.1) hy.2) (one_div_le_one_div_of_le hp' hy.1)
  · have hn' : (b.hi:ℝ)<0 := by exact_mod_cast hn
    simpa [holds,inv] using And.intro
      (one_div_le_one_div_of_neg_of_le hn' hy.2) (one_div_le_one_div_of_neg_of_le (hy.2.trans_lt hn') hy.1)
theorem div_ok {a b : B} {x y : ℝ} (hx : a.holds x) (hy : b.holds y)
    (safe : 0<b.lo ∨ b.hi<0) : (a.div b).holds (x/y) := by
  simpa [div,div_eq_mul_inv] using mul_ok hx (inv_ok hy safe)
end B

def dy (lo hi : ℤ) : B := ⟨(lo : ℚ)/2^52,(hi : ℚ)/2^52⟩
structure Row where
  a : B
  c : B
  d : B
  ac : B
  cc : B
  deriving Inhabited
abbrev Table := Array Row
def val (t : Table) (n : ℕ) := t.getD n default
structure Box where
  ql : ℚ
  qh : ℚ
  xl : ℚ
  xh : ℚ
  deriving Inhabited
def Box.q (b : Box) : B := ⟨b.ql,b.qh⟩
def Box.beta (b : Box) : B := ⟨1/2-b.qh,1/2-b.ql⟩
def Box.mu (b : Box) : B := ⟨b.beta.lo*b.xl,b.beta.hi*b.xh⟩
def Box.q0 (b : Box) := (b.ql+b.qh)/2
def Box.nu (b : Box) := (b.mu.lo+b.mu.hi)/2
def Box.dq (b : Box) := b.q.sub (B.pt b.q0)
def Box.e (b : Box) := b.q.mul (b.mu.sub (B.pt b.nu))
def Box.jBase (b : Box) :=
  b.q.mul ((B.pt (b.nu^2)).add ((b.beta.sub (B.pt (2*b.nu))).mul b.mu))
def Box.j (b : Box) (i : ℕ) : B := ⟨0, b.beta.hi^i * max 0 b.jBase.hi⟩

def lagB (k : ℕ) (f : ℕ → B) (n : ℕ) := if k ≤ n then f (n-k) else B.pt 0
def lagR (k : ℕ) (f : ℕ → ℝ) (n : ℕ) := if k ≤ n then f (n-k) else 0
def sumB (f : ℕ → B) : ℕ → B
  | 0 => B.pt 0
  | n+1 => (sumB f n).add (f n)
def sumR (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i
theorem sum_ok {f : ℕ → B} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i<n, (f i).holds (g i)) :
    (sumB f n).holds (sumR g n) := by
  induction n with
  | zero => simp [sumB,sumR,B.pt,B.holds]
  | succ n ih =>
    rw [sumR,Finset.sum_range_succ]
    exact B.add_ok (ih fun i hi => h i (by omega)) (h n (by omega))
def signedB (i : ℕ) (z : B) := if i%2=0 then z else z.neg
def signedR (i : ℕ) (z : ℝ) := if i%2=0 then z else -z
theorem signed_ok {z : B} {x : ℝ} (h : z.holds x) (i : ℕ) :
    (signedB i z).holds (signedR i x) := by
  by_cases hi : i%2=0 <;> simp [signedB,signedR,hi,h,B.neg_ok h]
end ChenLin.FrozenBox
