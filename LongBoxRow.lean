import Mathlib

/-! Exact row semantics for the low-variance long-segment certificate. -/
namespace ChenLin.LongBoxTable

structure Entry (α : Type) where
  lo : α
  hi : α
  near : Bool
  first : ℕ
  c : α
  rho : α
  g0 : α
  H : α
  deriving Inhabited

abbrev Row := Entry ℚ
def Entry.real (r : Row) : Entry ℝ :=
  ⟨r.lo,r.hi,r.near,r.first,r.c,r.rho,r.g0,r.H⟩

namespace Entry
variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
def B (r : Entry α) := min ((637/1000:α)^2) (1/2-r.lo)
def chi (r : Entry α) := if r.near then 712/1000 else r.c
def u (r : Entry α) := r.g0^2
def Hsq (r : Entry α) := (1+r.B/r.u)/r.u
def Jsq (r : Entry α) := min r.Hsq (max 1 ((1+r.B/r.u)*(1-r.B+r.B^2/r.u)^2)/r.u)
def Rlo (r : Entry α) := 1-r.chi*r.hi
def Dtop (r : Entry α) := r.hi*r.H/(r.Rlo-r.rho)
def D (r : Entry α) := max (r.Dtop+(r.rho/r.Rlo)^(r.first-1)*max 0 (r.rho-r.Dtop)) (r.hi*r.Jsq)
def w (r : Entry α) := 712/1000-r.lo/5
def E (r : Entry α) :=
  if r.near then (84/25-1)*r.c else
    (84/25-1)*(r.c+r.c^2*r.lo/2)+((r.first:α)-84/25)*(r.c-r.w)/(1-r.w*r.lo)
def gamma (r : Entry α) := r.E+r.E^2*r.lo/2
end Entry

structure Bounds {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (r : Entry α) : Prop where
  lo_nonneg : 0 ≤ r.lo
  ordered : r.lo ≤ r.hi
  hi_le : r.hi ≤ 23/100
  first_ge : 4 ≤ r.first
  first_le : r.first ≤ 10
  B_nonneg : 0 ≤ r.B
  B_half : r.B ≤ 1/2
  B_rho : r.B ≤ r.rho^2
  gpos : 0 < r.g0
  g_le_one : r.g0 ≤ 1
  g_square : (2*r.g0-1)^2 ≤ 1-4*r.hi
  rho_nonneg : 0 ≤ r.rho
  rho_lt_Rlo : r.rho < r.Rlo
  H_nonneg : 0 ≤ r.H
  Hsq_le : r.Hsq ≤ r.H^2
  Jsq_nonneg : 0 ≤ r.Jsq
  E_pos : 0 < r.E
  gamma_nonneg : 0 ≤ r.gamma
  D_nonneg : 0 ≤ r.D
  D_le : r.D ≤ 1+r.lo*r.gamma
  gain : r.Jsq ≤ r.gamma*(1+r.lo*r.gamma-r.D)
  c_nonneg : 0 ≤ r.c
  c_le_one : r.c ≤ 1
  chi_ge_c : r.c ≤ r.chi
  chi_le_one : r.chi ≤ 1
  w_nonneg : 0 ≤ r.w
  w_le_c : r.near = false → r.w ≤ r.c
  poly_bracket : 0 ≤ 2*r.c-1-r.c^2*r.hi
  ordinary_rate : r.near = false →
    0 ≤ 1-r.c*(1+r.B)+r.c*r.lo*(2*r.c-1-r.c^2*r.hi)
  near_c : r.near = true → r.c = 711/1000
  near_hi : r.near = true → r.hi ≤ 1/100
  band4 : 4 < r.first → 1189/10000 ≤ r.lo
  band5 : 5 < r.first → 131/1000 ≤ r.lo
  band6 : 6 < r.first → 1087/7500 ≤ r.lo
  band7 : 7 < r.first → 1219/7500 ≤ r.lo
  band8 : 8 < r.first → 1127/6000 ≤ r.lo
  band9 : 9 < r.first → 1073/5000 ≤ r.lo

mk_iff_of_inductive_prop ChenLin.LongBoxTable.Bounds ChenLin.LongBoxTable.bounds_iff
instance (r : Row) : Decidable (Bounds r) := decidable_of_iff _ (bounds_iff r).symm

set_option maxHeartbeats 3000000 in
theorem real_bounds {r : Row} (h : Bounds r) : Bounds r.real := by
  rw [bounds_iff] at h ⊢
  cases hb : r.near <;>
    simp only [Entry.real,Entry.gamma,Entry.E,Entry.D,Entry.Dtop,Entry.Rlo,Entry.chi,
      Entry.Jsq,Entry.Hsq,Entry.u,Entry.B,Entry.w,hb,if_true,if_false,
      Bool.false_eq_true,Bool.true_eq_false] at h ⊢ <;>
    rify at h ⊢ <;> exact h

end ChenLin.LongBoxTable
