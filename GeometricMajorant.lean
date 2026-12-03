import MomentResolvent
import ShortBlockFinite

/-! Cubic geometric majorants for consistently oriented paths on finite
tournament kernels of variance at most one quarter. -/

namespace ChenLin.GeometricMajorant
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.MassRatios ChenLin.MomentResolvent PowerSeries
open scoped PowerSeries BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

private theorem atom_balance (q b : ℝ) (n : ℕ) :
    seq (atom q b) n = (if n=0 then 1 else 0) +
      lag 1 (seq (atom q b)) n - q*lag 2 (seq (refA q b)) n := by
  let A := refA q b
  let P := atom q b
  have h : P-X^1*P+C q*(X^2*A)=1 := by
    convert cubic_refA q b using 1
    change unitQuadratic b*A-X^1*(unitQuadratic b*A)+C q*(X^2*A)=cubic q b*A
    unfold cubic; ring
  have hh := congrArg (fun S : Series => seq S n) h
  have h1 : seq 1 n = if n=0 then 1 else 0 := coeff_one n
  simp only [seq_sub,seq_add,seq_scale,seq_lag,h1] at hh
  change seq P n = _
  linarith only [hh]

theorem positive_atom {q b g : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hgq : q ≤ g*(1-g)) (hgb : b ≤ g^2) (n : ℕ) :
    0 ≤ seq (refA q b) n ∧ seq (refA q b) n ≤ seq (atom q b) n ∧
      g*seq (atom q b) n ≤ seq (atom q b) (n+1) := by
  let A := seq (refA q b)
  let P := seq (atom q b)
  change 0 ≤ A n ∧ A n ≤ P n ∧ g*P n ≤ P (n+1)
  have p0 : P 0 = 1 := by simpa [P,lag] using atom_balance q b 0
  have p1 : P 1 = 1 := by simpa [P,lag,show seq (atom q b) 0=1 from p0] using atom_balance q b 1
  have a0 : A 0 = 1 := by simpa [A,lag] using refA_rec q b 0
  have a1 : A 1 = 1 := by simpa [A,lag,show seq (refA q b) 0=1 from a0] using refA_rec q b 1
  have ps (k : ℕ) : P (k+2)=P (k+1)-q*A k := by
    simpa [P,A,lag,show 1 ≤ k+2 by omega,show 2 ≤ k+2 by omega] using atom_balance q b (k+2)
  have as' (k : ℕ) : A (k+2) = P (k+2)-b*A k := by
    have h := atom_rec q b (k+2)
    simp [lag,show 2 ≤ k+2 by omega] at h
    change _ = _ + b*A k at h
    change _ = seq (atom q b) _ - _
    linarith only [h]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|n := n
    · simp [p0,p1,a0,hg1]
    · have hp := ih n (by omega)
      have hl : 0 ≤ P n := hp.1.trans hp.2.1
      have hnext : g*P (n+1) ≤ P (n+2) := by
        rw [ps]
        nlinarith only [mul_le_mul_of_nonneg_left hp.2.1 hq,
          mul_le_mul_of_nonneg_right hgq hl,mul_le_mul_of_nonneg_right hp.2.2 (sub_nonneg.mpr hg1)]
      refine ⟨?_,?_,hnext⟩
      · cases n with
        | zero => rw [a1]; norm_num
        | succ k =>
          have hk := ih k (by omega)
          have hk0 : 0 ≤ P k := hk.1.trans hk.2.1
          rw [as']
          nlinarith only [hp.2.2,mul_le_mul_of_nonneg_left hk.2.2 hg,
            mul_le_mul_of_nonneg_right hgb hk0,mul_le_mul_of_nonneg_left hk.2.1 hb]
      · cases n with
        | zero => rw [a1,p1]
        | succ k =>
          rw [as']; linarith only [mul_nonneg hb (ih k (by omega)).1]

def defect (K : Kernel V) (b : ℝ) (j : ℕ) : ℝ := b*moment K j - moment K (j+1)

private theorem defect_identity (K : Kernel V) (b : ℝ) :
    unitQuadratic b * evenSeries (moment K) =
      C (degreeVariance K)+X^2*evenSeries (defect K b) := by
  let A := evenSeries (moment K)
  let T := evenSeries (fun j => moment K (j+1))
  have h : evenSeries (defect K b) = C b*A-T := by
    ext n
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
    · generalize n/2=j at hn; subst n
      simp only [A,T,map_sub,coeff_C_mul,even_coeff,defect]; ring
    · generalize n/2=j at hn; subst n
      simp only [A,T,map_sub,coeff_C_mul,odd_coeff,mul_zero,sub_zero]
  have h₀ : A=C (degreeVariance K)-X^2*T := by simpa [A,T,moment_zero] using even_shift (moment K)
  rw [h]; unfold unitQuadratic
  change (1+C b*X^2)*A = _
  linear_combination h₀

theorem defect_comparison {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (b : ℝ) :
    atom (degreeVariance K) b - D K =
      X^4*(refA (degreeVariance K) b*(evenSeries (defect K b)*D K)) := by
  let q := degreeVariance K
  let F := D K
  let M := evenSeries (moment K)
  let E := evenSeries (defect K b)
  let U := unitQuadratic b
  let A := refA q b
  have hg : (1-X+X^2*M)*F=1 := generating_identity hc
  have he : U*M=C q+X^2*E := defect_identity K b
  have ha : ((1-X)*U+C q*X^2)*A=1 := cubic_refA q b
  change U*A-F = X^4*(A*(E*F))
  linear_combination -(A*U)*hg + (X^2*A*F)*he + F*ha

set_option maxHeartbeats 400000 in
theorem defect_product_nonneg {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    {b g : ℝ} (hg : 0 ≤ g) (hbg : b≤g^2)
    (hstep : ∀ j, moment K (j+1) ≤ b*moment K j)
    (hpair : ∀ j, 0 ≤ mass K j ∧ g*mass K j ≤ mass K (j+1)) (n : ℕ) :
    0 ≤ seq (evenSeries (defect K b)*D K) n := by
  let w := defect K b
  have h0 (j : ℕ) : 0 ≤ w j := sub_nonneg.mpr (hstep j)
  have hdec (j : ℕ) : w (j+1) ≤ b*w j := by
    change b*moment K (j+1)-moment K (j+2) ≤ b*(b*moment K j-moment K (j+1))
    nlinarith only [moment_quadratic hc j b]
  let t := fun j => mass K (n-2*j)*w j
  have hp (j : ℕ) (_ : j ≤ n/2) : 0≤t j := mul_nonneg (hpair _).1 (h0 _)
  have hm (j : ℕ) (hj : j < n/2) : t (j+1) ≤ t j := by
    let k := n-2*(j+1)
    have hk : k+2=n-2*j := by dsimp [k]; omega
    have hpow : g^2*mass K k ≤ mass K (k+2) := by
      nlinarith only [mul_le_mul_of_nonneg_left (hpair k).2 hg,(hpair (k+1)).2]
    change mass K k*w (j+1) ≤ mass K (n-2*j)*w j
    rw [←hk]
    nlinarith only [mul_le_mul_of_nonneg_left (hdec j) (hpair k).1,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbg (hpair k).1) (h0 j),
      mul_le_mul_of_nonneg_right hpow (h0 j)]
  rw [seq_product]; unfold convolve
  have hh : (∑ i ∈ Finset.range (n+1), seq (evenSeries (defect K b)) i * seq (D K) (n-i)) =
      ∑ j ∈ Finset.range (n/2+1), (-1:ℝ)^j*t j := by
    apply sum_even_terms
    · intro j; change coeff _ (evenSeries w)*coeff _ (mk (mass K)) = _
      rw [even_coeff,coeff_mk]; dsimp [t]; ring
    · intro j; change coeff _ (evenSeries w)*_ = _; rw [odd_coeff,zero_mul]
  rw [hh]
  exact (alternating_bounds (n/2) t hp hm).1

private def majorValue (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => r^n

private def H (r : ℝ) : Series := mk (majorValue r)

private theorem cubic_product (q b : ℝ) (f : Series) (n : ℕ) :
    seq (cubic q b*f) n = seq f n-lag 1 (seq f) n +
      (q+b)*lag 2 (seq f) n-b*lag 3 (seq f) n := by
  have h : cubic q b*f = f-X^1*f+C (q+b)*(X^2*f)-C b*(X^3*f) := by
    unfold cubic unitQuadratic; rw [map_add]; ring
  rw [h]; simp only [seq_sub,seq_add,seq_scale,seq_lag]

private theorem residual_major_nonneg {q b r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hq : 1-q≤r) (hpoly : 0≤r^3-r^2+(q+b)*r-b) (n : ℕ) :
    0 ≤ seq (cubic q b*H r-unitQuadratic b) n := by
  have hu : seq (unitQuadratic b) n = (if n=0 then 1 else 0) + (if n=2 then b else 0) := by
    change coeff n (1+C b*X^2) = _
    rw [map_add,coeff_one,coeff_C_mul_X_pow]
  have hs : seq (H r) = majorValue r := by funext j; exact coeff_mk _ _
  rw [seq_sub,cubic_product,hu,hs]
  obtain _|_|_|_|n := n
  · norm_num [lag,majorValue]
  · norm_num [lag,majorValue]
  · norm_num [lag,majorValue]; linarith
  · norm_num [lag,majorValue]; nlinarith only [hq,sq_nonneg (1-r)]
  · simp only [lag,show 1 ≤ n+1+1+1+1 by omega,show 2 ≤ n+1+1+1+1 by omega,
      show 3 ≤ n+1+1+1+1 by omega,if_true,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
      majorValue,Nat.succ_ne_zero,if_false,show n+1+1+1+1≠2 by omega,add_zero,sub_zero]
    simp only [pow_succ]
    nlinarith only [mul_nonneg (pow_nonneg hr n) hpoly]

private theorem product_positive {f g : Series} (hf : ∀ n, 0 ≤ seq f n) (hg : ∀ n, 0 ≤ seq g n)
    (n : ℕ) : 0 ≤ seq (f*g) n := by
  rw [seq_product]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg (n-i))

/-- The cubic certificate accepts any admissible upper bound on the
normalized moment ratios. Its conclusion is the actual finite path mean. -/
theorem cubic_geometric {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hrange : ∀ i j, K i j ∈ Set.Icc 0 2) (hqmax : degreeVariance K ≤ 1/4)
    {b r : ℝ} (hb : 0≤b) (hbs : b≤1/2-degreeVariance K)
    (hstep : ∀ j, moment K (j+1) ≤ b*moment K j)
    (hr : 0≤r) (hr1 : r≤1) (hl : 1-degreeVariance K≤r)
    (hpoly : 0≤r^3-r^2+(degreeVariance K+b)*r-b) (n : ℕ) :
    mass K (n+1) ≤ r^n := by
  let q := degreeVariance K
  let g := lowerRatio q
  have hq : 0≤q := average_nonneg fun i => sq_nonneg _
  change q ≤ 1/4 at hqmax
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-4*q)
  have hs0 := Real.sqrt_nonneg (1-4*q)
  have hg : 0≤g := by dsimp [g,lowerRatio]; positivity
  have hg1 : g≤1 := by dsimp [g,lowerRatio]; nlinarith
  have hgq : q≤g*(1-g) := by dsimp [g,lowerRatio]; nlinarith
  change b ≤ 1/2-q at hbs
  have hgb : b≤g^2 := by dsimp [g,lowerRatio]; nlinarith
  have hA (i : ℕ) : 0 ≤ seq (refA q b) i := (positive_atom hq hb hg hg1 hgq hgb i).1
  have hp (j : ℕ) : 0 ≤ mass K j ∧ g*mass K j ≤ mass K (j+1) := by
    have h := adjacent_small_variance hc hrange hqmax j
    exact ⟨h.1,h.2.1⟩
  have hd := defect_product_nonneg hc hg hgb hstep hp
  have hdif (i : ℕ) : 0 ≤ seq (atom q b-D K) i := by
    rw [defect_comparison hc,seq_lag]
    unfold lag; split
    · exact product_positive hA hd _
    · exact le_rfl
  have heq : H r-atom q b = refA q b*(cubic q b*H r-unitQuadratic b) := by
    unfold atom
    linear_combination -(H r)*cubic_refA q b
  have hfin := product_positive hA (residual_major_nonneg hr hr1 hl hpoly) (n+1)
  rw [←heq,seq_sub] at hfin
  have hlow := hdif (n+1)
  rw [seq_sub] at hlow
  have hH : seq (H r) (n+1) = r^n := coeff_mk _ _
  have hD : seq (D K) (n+1) = mass K (n+1) := coeff_mk _ _
  rw [hH] at hfin
  rw [hD] at hlow
  exact (sub_nonneg.mp hlow).trans (sub_nonneg.mp hfin)

def supportBound (q : ℝ) := min ShortGram.a (1/2-q)

theorem sharp_moment_step {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (j : ℕ) :
    moment K (j+1) ≤ supportBound (degreeVariance K)*moment K j := by
  apply ShortBlock.centered_min hc hr
  cases j with
  | zero => exact bias_mean hc
  | succ j => exact block_mean hc _

theorem cubic_geometric_sharp {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hrange : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ≤ 1/4)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hl : 1-degreeVariance K≤r)
    (hpoly : 0≤r^3-r^2+(degreeVariance K+supportBound (degreeVariance K))*r-supportBound (degreeVariance K))
    (n : ℕ) : mass K (n+1) ≤ r^n := by
  apply cubic_geometric hc hrange hq _ (min_le_right _ _) (sharp_moment_step hc hrange) hr hr1 hl hpoly
  exact le_min (by linarith [ShortGram.a_bounds.1]) (by linarith)

theorem transition_means {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hrange : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hq : degreeVariance K ∈ Set.Icc 0.23 (1/4)) (n : ℕ) :
    mass K (n+1) ≤ (0.798:ℝ)^n := by
  have hb : supportBound (degreeVariance K) ≤ 1/2-degreeVariance K := min_le_right _ _
  apply cubic_geometric_sharp hc hrange hq.2 (by norm_num) (by norm_num)
    (by linarith [hq.1])
  nlinarith only [hb,hq.1]

#print axioms cubic_geometric_sharp
#print axioms transition_means

/-- The uniform base with sharp linear coefficient in the small-variance
regime. A tighter cubic root may be used by individual boxes. -/
theorem linear_rate_means {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hrange : ∀ i j, K i j ∈ Set.Icc 0 2) (hqmax : degreeVariance K ≤ 1/4) (n : ℕ) :
    mass K (n+1) ≤ (1-ShortGram.c*degreeVariance K)^n := by
  let q := degreeVariance K
  let c := ShortGram.c
  let b := supportBound q
  have hq : 0≤q := average_nonneg fun i => sq_nonneg _
  have hc0 : 0.711<c := ShortGram.constants.1
  have hc1 : c<0.712 := ShortGram.constants.2.1
  have hcp : 0<c := by linarith
  have he : c*(1+ShortGram.a)=1 := by
    change (1/(1+ShortGram.a))*(1+ShortGram.a)=1
    have h : 1+ShortGram.a ≠ 0 := by linarith [ShortGram.a_bounds.1]
    field_simp
  have hb : b ≤ ShortGram.a := min_le_left _ _
  have h0 : 0 ≤ 1-c-c*b := by nlinarith only [he,mul_le_mul_of_nonneg_left hb hcp.le]
  have h1 : 0 ≤ 2*c-1-c^2*q := by
    change q≤1/4 at hqmax
    have hs : c^2 ≤ 1 := by nlinarith [mul_nonneg (show 0≤1-c by linarith) (show 0≤1+c by linarith)]
    nlinarith only [hc0,hqmax,mul_le_mul_of_nonneg_right hs hq]
  have hq1 := mul_le_mul_of_nonneg_right (show c≤1 by linarith) hq
  apply cubic_geometric_sharp hc hrange hqmax
  · change 0 ≤ 1-c*q; change q≤1/4 at hqmax; linarith
  · change 1-c*q ≤ 1; linarith [mul_nonneg hcp.le hq]
  · change 1-q ≤ 1-c*q; linarith
  · change 0 ≤ (1-c*q)^3-(1-c*q)^2+(q+b)*(1-c*q)-b
    nlinarith only [mul_nonneg hq h0, mul_nonneg (mul_nonneg hcp.le (sq_nonneg q)) h1]

#print axioms linear_rate_means

end
end ChenLin.GeometricMajorant
