import FrozenBoxTables
import FrozenBoxSound

namespace ChenLin.FrozenBox
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_box0 : check box0 tab0 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_box1 : check box1 tab1 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_box2 : check box2 tab2 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_box3 : check box3 tab3 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_box4 : check box4 tab4 17 = true := by decide +kernel

def admissible (b : Box) (q x : ℝ) : Prop :=
  b.q.holds q ∧ (b.xl : ℝ) ≤ x ∧ x ≤ (b.xh : ℝ)

theorem cover {q x : ℝ} (hq : q ∈ Set.Icc (1/4:ℝ) (5/16)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ b t N, (0 ≤ b.xl ∧ b.qh ≤ 1/2) ∧ admissible b q x ∧
      N ∈ Set.Icc 14 40 ∧ check b t N = true := by
  rcases hq with ⟨hql,hqh⟩
  rcases hx with ⟨hxl,hxh⟩
  by_cases hx1 : x ≤ 1/2
  · refine ⟨box4,tab4,17 ,by decide +kernel,?_,by decide,check_box4⟩
    norm_num [admissible,Box.q,B.holds,box4] <;> exact ⟨⟨hql,hqh⟩,hxl,hx1⟩
  by_cases hx2 : x ≤ 3/4
  · refine ⟨box3,tab3,25 ,by decide +kernel,?_,by decide,check_box3⟩
    norm_num [admissible,Box.q,B.holds,box3] <;> exact ⟨⟨hql,hqh⟩,by linarith,hx2⟩
  by_cases hq1 : 9/32 ≤ q
  · refine ⟨box0,tab0,14 ,by decide +kernel,?_,by decide,check_box0⟩
    norm_num [admissible,Box.q,B.holds,box0] <;> exact ⟨⟨hq1,hqh⟩,by linarith,hxh⟩
  by_cases hx3 : x ≤ 7/8
  · refine ⟨box2,tab2,29 ,by decide +kernel,?_,by decide,check_box2⟩
    norm_num [admissible,Box.q,B.holds,box2] <;> exact ⟨⟨hql,by linarith⟩,by linarith,hx3⟩
  · refine ⟨box1,tab1,40 ,by decide +kernel,?_,by decide,check_box1⟩
    norm_num [admissible,Box.q,B.holds,box1] <;> exact ⟨⟨hql,by linarith⟩,by linarith,hxh⟩

def remainderBound (b : Box) (q x : ℝ) (J : ℕ → ℝ) : Prop :=
  ∀ i, 0 ≤ J i ∧ J i ≤ (1/2-q)^i *
    (q * ((b.nu : ℝ)^2 + ((1/2-q)-2*b.nu)*((1/2-q)*x)))

/-- Every actual nonnegative scalar recurrence in the rectangle passes the
prefix and terminal inequalities for one of the five stopping lengths. -/
theorem rectangle {q x : ℝ} {D : ℕ → ℝ}
    (hq : q ∈ Set.Icc (1/4:ℝ) (5/16)) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (models : ∀ b, admissible b q x → ∃ J A C,
      remainderBound b q x J ∧ ScalarModel b q ((1/2-q)*x) J A C D) :
    ∃ N ∈ Set.Icc 14 40, conclusion D N := by
  obtain ⟨b,t,N,hb,hbqx,hN,hcheck⟩ := cover hq hx
  obtain ⟨J,A,C,hJ,model⟩ := models b hbqx
  obtain ⟨hdq,he,hcap⟩ := params hb hbqx.1 hbqx.2 hJ
  exact ⟨N,hN,sound (by have := hN.1; omega) hcheck hdq he hcap model⟩

#print axioms check_box0
#print axioms check_box1
#print axioms check_box2
#print axioms check_box3
#print axioms check_box4
#print axioms rectangle
end ChenLin.FrozenBox
