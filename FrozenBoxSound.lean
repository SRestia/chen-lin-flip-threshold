import FrozenBoxOps

namespace ChenLin.FrozenBox

private theorem sum_even_entries (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), if i%2=0 then f (i/2) else 0) =
      ∑ j ∈ Finset.range (m/2+1), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : (m+1)%2=0
    · rw [if_pos h,show (m+1)/2=m/2+1 by omega,Finset.sum_range_succ f (m/2+1)]
    · rw [if_neg h,add_zero,show (m+1)/2=m/2 by omega]

def evenR (J : ℕ → ℝ) (r : ℕ) := if r%2=0 then (-1:ℝ)^(r/2)*J (r/2) else 0

/-- Expand the even-series convolution in the coefficient resolvent. -/
theorem tail_eq (J f : ℕ → ℝ) (n : ℕ) :
    lagR 6 (convR (evenR J) f) n =
      sumR (fun i => signedR i (J i * f (n-6-2*i))) (terms n) := by
  by_cases h6 : 6≤n
  · simp only [lagR,if_pos h6,convR,sumR,terms]
    rw [←sum_even_entries]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i%2=0
    · have h2 : 2*(i/2)=i := by omega
      simp only [evenR,if_pos hi,h2,mul_assoc]
      rw [neg_one_pow_eq_pow_mod_two]
      by_cases hz : (i/2)%2=0
      · simp [signedR,hz]
      · simp [signedR,show (i/2)%2=1 by omega]
    · simp [evenR,hi]
  · simp [lagR,terms,h6,sumR]

structure ScalarModel (b : Box) (q μ : ℝ) (J A C D : ℕ → ℝ) : Prop where
  a : ∀ n, A n = (if n=0 then 1 else 0) + lagR 1 A n -
    ((b.q0 : ℝ)+b.nu)*lagR 2 A n + b.nu*lagR 3 A n
  c : ∀ n, C n = A n - b.nu*lagR 2 C n
  d : ∀ n, D n = (A n+b.nu*lagR 2 A n) - (q-b.q0)*lagR 2 (convR A D) n +
    q*(μ-b.nu)*lagR 4 (convR C D) n -
    sumR (fun i => signedR i (J i*convR C D (n-6-2*i))) (terms n)
  unit : ∀ n, D n ∈ Set.Icc (0:ℝ) 1

theorem params {b : Box} {q x : ℝ} {J : ℕ → ℝ}
    (hb : 0 ≤ b.xl ∧ b.qh ≤ 1/2)
    (hq : b.q.holds q) (hx : (b.xl : ℝ) ≤ x ∧ x ≤ (b.xh : ℝ))
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ (1/2-q)^i *
      (q * ((b.nu : ℝ)^2 + ((1/2-q)-2*b.nu)*((1/2-q)*x)))) :
    b.dq.holds (q-b.q0) ∧ b.e.holds (q*((1/2-q)*x-b.nu)) ∧
    ∀ i, (b.j i).holds (J i) := by
  have hβ : b.beta.holds (1/2-q) := by
    simpa [Box.beta,B.holds,Box.q] using
      And.intro (sub_le_sub_left hq.2 (1/2:ℝ)) (sub_le_sub_left hq.1 (1/2:ℝ))
  have hβlo : 0 ≤ (b.beta.lo : ℝ) := by
    change 0 ≤ (((1/2:ℚ)-b.qh : ℚ):ℝ)
    exact_mod_cast (sub_nonneg.mpr hb.2)
  have hxlo : 0 ≤ (b.xl : ℝ) := by exact_mod_cast hb.1
  have hβreal := hβlo.trans hβ.1
  have hxreal := hxlo.trans hx.1
  have hμ : b.mu.holds ((1/2-q)*x) := by
    simpa [Box.mu,B.holds] using And.intro
      (mul_le_mul hβ.1 hx.1 hxlo hβreal)
      (mul_le_mul hβ.2 hx.2 hxreal (hβreal.trans hβ.2))
  have h0 := B.add_ok (B.point (b.nu^2))
    (B.mul_ok (B.sub_ok hβ (B.point (2*b.nu))) hμ)
  have hj := B.mul_ok hq h0
  have hj' : b.jBase.holds (q*((b.nu:ℝ)^2+(1/2-q-2*b.nu)*((1/2-q)*x))) := by
    simpa [Box.jBase] using hj
  refine ⟨B.sub_ok hq (B.point b.q0),B.mul_ok hq (B.sub_ok hμ (B.point b.nu)),?_⟩
  intro i
  refine ⟨by simpa [Box.j] using (hJ i).1,?_⟩
  have hi := (hJ i).2
  have hu : q*((b.nu:ℝ)^2+(1/2-q-2*b.nu)*((1/2-q)*x)) ≤ max 0 (b.jBase.hi:ℝ) :=
    hj'.2.trans (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_left hu (pow_nonneg hβreal i)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβreal hβ.2 i)
    (le_max_left (0:ℝ) (b.jBase.hi:ℝ))
  simpa [Box.j] using hi.trans (h1.trans h2)

private theorem lag_ok {f : ℕ → B} {g : ℕ → ℝ} {n k : ℕ} (hk : 0<k)
    (h : ∀ i<n, (f i).holds (g i)) : (lagB k f n).holds (lagR k g n) := by
  by_cases hn : k≤n
  · simpa [lagB,lagR,hn] using h (n-k) (by omega)
  · simp [lagB,lagR,hn,B.pt,B.holds]

structure Inside (t : Table) (A C D : ℕ → ℝ) (n : ℕ) : Prop where
  a : (val t n).a.holds (A n)
  c : (val t n).c.holds (C n)
  d : (val t n).d.holds (D n)
  ac : (val t n).ac.holds (convR A D n)
  cc : (val t n).cc.holds (convR C D n)

private theorem inside {b : Box} {t : Table} {N : ℕ} {q μ : ℝ} {J A C D : ℕ → ℝ}
    (ht : ∀ i<N, rowCheck b t i = true)
    (hdq : b.dq.holds (q-b.q0)) (he : b.e.holds (q*(μ-b.nu)))
    (hJ : ∀ i, (b.j i).holds (J i)) (m : ScalarModel b q μ J A C D) :
    ∀ n<N, Inside t A C D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have prev : ∀ i<n, Inside t A C D i := fun i hi => ih i hi (by omega)
    have row := ht n hn
    simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨⟨⟨⟨⟨ha,hc⟩,hd⟩,hac⟩,hcc⟩,_⟩ := row
    have hR : (unitB n).holds (if n=0 then 1 else 0) := by
      by_cases hz : n=0 <;> simp [unitB,hz,B.pt,B.holds]
    have al {k : ℕ} (hk : k>0) := lag_ok (f:=fun i => (val t i).a) hk (fun i hi => (prev i hi).a)
    have cl {k : ℕ} (hk : k>0) := lag_ok (f:=fun i => (val t i).c) hk (fun i hi => (prev i hi).c)
    have hA : (val t n).a.holds (A n) := by
      rw [m.a n]
      apply B.of_covers ha
      simpa [opA] using B.add_ok (B.sub_ok (B.add_ok hR (al (by decide : 0<1)))
        (B.mul_ok (B.point (b.q0+b.nu)) (al (by decide : 0<2))))
        (B.mul_ok (B.point b.nu) (al (by decide : 0<3)))
    have hC : (val t n).c.holds (C n) := by
      rw [m.c n]
      exact B.of_covers hc (B.sub_ok hA (B.mul_ok (B.point b.nu) (cl (by decide : 0<2))))
    have hTail := sum_ok (f:=fun i => signedB i ((b.j i).mul (val t (n-6-2*i)).cc))
      (terms n) (g:=fun i => signedR i (J i * convR C D (n-6-2*i))) (by
        intro i hi
        have h6 : 6≤n := by by_contra! h; simp [terms,show ¬6≤n by omega] at hi
        exact signed_ok (B.mul_ok (hJ i) (prev _ (by omega)).cc) i)
    have hD : (val t n).d.holds (D n) := by
      apply B.of_covers hd
      apply B.clip_ok _ (m.unit n)
      rw [m.d n]
      exact B.sub_ok (B.add_ok (B.sub_ok (B.add_ok hA (B.mul_ok (B.point b.nu) (al (by decide : 0<2))))
        (B.mul_ok hdq (lag_ok (by decide : 0<2) fun i hi => (prev i hi).ac)))
        (B.mul_ok he (lag_ok (by decide : 0<4) fun i hi => (prev i hi).cc))) hTail
    have includeA (i : ℕ) (hi : i≤n) : (val t i).a.holds (A i) := by
      rcases lt_or_eq_of_le hi with h|rfl
      · exact (prev i h).a
      · exact hA
    have includeC (i : ℕ) (hi : i≤n) : (val t i).c.holds (C i) := by
      rcases lt_or_eq_of_le hi with h|rfl
      · exact (prev i h).c
      · exact hC
    have includeD (i : ℕ) (hi : i≤n) : (val t i).d.holds (D i) := by
      rcases lt_or_eq_of_le hi with h|rfl
      · exact (prev i h).d
      · exact hD
    refine ⟨hA,hC,hD,B.of_covers hac ?_,B.of_covers hcc ?_⟩
    · exact sum_ok (n+1) fun i hi => B.mul_ok (includeA i (by omega)) (includeD _ (by omega))
    · exact sum_ok (n+1) fun i hi => B.mul_ok (includeC i (by omega)) (includeD _ (by omega))

def conclusion (D : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ n, 0<n → n<N → D n ≤ (399/500:ℝ)^(n-1)) ∧ 2*D (N-1) ≤ (399/500:ℝ)^N

theorem sound {b : Box} {t : Table} {N : ℕ} {q μ : ℝ} {J A C D : ℕ → ℝ}
    (hN : 0<N) (checkOK : check b t N = true)
    (hdq : b.dq.holds (q-b.q0)) (he : b.e.holds (q*(μ-b.nu)))
    (hJ : ∀ i, (b.j i).holds (J i)) (m : ScalarModel b q μ J A C D) :
    conclusion D N := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at checkOK
  have rows := inside checkOK.1 hdq he hJ m
  constructor
  · intro n hn hlt
    have h := checkOK.1 n hlt
    simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have h' := h.2.resolve_left (by omega)
    have hu : ((val t n).d.hi:ℝ) ≤ ((399/500:ℝ)^(n-1)) := by
      simpa [rate] using (Rat.cast_le (K := ℝ)).2 h'
    exact (rows n hlt).d.2.trans hu
  · have hu : 2*((val t (N-1)).d.hi:ℝ) ≤ ((399/500:ℝ)^N) := by
      simpa [rate] using (Rat.cast_le (K := ℝ)).2 checkOK.2
    exact (mul_le_mul_of_nonneg_left (rows (N-1) (by omega)).d.2 (by norm_num)).trans hu
end ChenLin.FrozenBox
