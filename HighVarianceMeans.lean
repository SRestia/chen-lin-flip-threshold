import MassRatios
import HighVarianceTail

/-! For degree variance at least 5/16, a single block of length eight
controls every directed-path mean. This proof uses exact inequalities for
the first three moments of the finite centered skew block. -/

namespace ChenLin.HighVarianceMeans
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.MassRatios ChenLin.GeometricTail
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem mean_eq_mass (K : Kernel V) (n : ℕ) : mean K true n = mass K n := by
  have h (t : ℕ) : power K true t (fun _ => 1) = profile K t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [power,ih,profile,List.replicate_succ,applyWord]
  exact congrArg avg (h n)

theorem mass_mem_unit {K : Kernel V} (hr : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hc : ∀ i j, K i j + K j i = 2) (hq : 1/4 ≤ degreeVariance K) (n : ℕ) :
    mass K n ∈ Set.Icc 0 1 := by
  have hpos (j : ℕ) (i : V) : 0 ≤ profile K j i := by
    induction j generalizing i with
    | zero => exact zero_le_one
    | succ j ih =>
      change 0 ≤ applyWord K (List.replicate (j+1) true) (fun _ => 1) i
      rw [List.replicate_succ]
      exact average_nonneg fun k => mul_nonneg (hr i k).1 (ih k)
  refine ⟨average_nonneg (hpos n),?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := initial_masses hc
  cases n with
  | zero => exact h0.le
  | succ n =>
    rw [←mean_eq_mass]
    have hm := geometric_of_prefix hr true (r := 1) (N := 4) (by norm_num) (by norm_num)
    have hp (j : ℕ) (hj : 0<j) (h4 : j<4) : mean K true j ≤ (1:ℝ)^(j-1) := by
      rw [mean_eq_mass,one_pow]; interval_cases j <;> linarith
    have hcut : 2*mean K true (4-1) ≤ (1:ℝ)^4 := by rw [mean_eq_mass]; norm_num; linarith
    simpa using hm hp hcut (n+1) (by omega)

private theorem prefix_eight {K : Kernel V} (hr : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hc : ∀ i j, K i j + K j i = 2) (hq : 5/16 ≤ degreeVariance K) :
    (∀ j, 0<j → j<8 → mass K j ≤ (0.798:ℝ)^(j-1)) ∧
      2*mass K 7 ≤ (0.798:ℝ)^8 := by
  let q := degreeVariance K
  let m := moment K 1
  let w := moment K 2
  have hH : q ≤ 1/3 := degreeVariance_le_third hr hc
  change 5/16 ≤ q at hq
  have hm : m ≤ (1/2-q)*q := by simpa [m,q,moment_zero] using moment_step hc hr 0
  have hw : 0 ≤ q*(1/2-q)^2-2*m*(1/2-q)+w := by
    simpa [m,q,w,moment_zero] using moment_quadratic hc 0 (1/2-q)
  obtain ⟨h0,h1,h2,h3⟩ := initial_masses hc
  change mass K 2 = 1-q at h2
  change mass K 3 = 1-2*q at h3
  have e4 := mass_difference_alternating hc 2
  have e5 := mass_difference_alternating hc 3
  have e6 := mass_difference_alternating hc 4
  have e7 := mass_difference_alternating hc 5
  norm_num [Finset.sum_range_succ,moment_zero,←show degreeVariance K = q from rfl,
    h0,h1] at e4 e5 e6 e7
  change mass K 3-mass K 4 = mass K 2*q-m at e4
  change mass K 4-mass K 5 = mass K 3*q-m at e5
  have a4 : mass K 4 = m+q^2-3*q+1 := by rw [h3,h2] at e4; linarith only [e4]
  have a5 : mass K 5 = 2*m+3*q^2-4*q+1 := by rw [h3,a4] at e5; linarith only [e5]
  have a6 : mass K 6 = (3-2*q)*m-q^3+6*q^2-5*q-w+1 := by
    rw [a5,a4,h2] at e6
    change _ = _*q+ -( (1-q)*m)+w at e6
    linarith only [e6]
  have a7 : mass K 7 = (4-6*q)*m-4*q^3+10*q^2-6*q-2*w+1 := by
    rw [a6,a5,h3] at e7
    change _ = _*q+ -( (1-2*q)*m)+w at e7
    linarith only [e7]
  have u4 : mass K 4 ≤ 1-5*q/2 := by linarith only [a4,hm]
  have u5 : mass K 5 ≤ q^2-3*q+1 := by linarith only [a5,hm]
  have u6 : mass K 6 ≤ 3*q^2-15*q/4+1 := by linarith only [a6,hm,hw]
  have u7 : mass K 7 ≤ 5*q^2-9*q/2+1 := by
    nlinarith only [a7,hw,mul_nonneg (show 0 ≤ 2-2*q by linarith) (sub_nonneg.mpr hm)]
  have hsec := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hH)
  have v7 : mass K 7 ≤ 21/256 := by nlinarith only [u7,hsec,hq]
  constructor
  · intro j hj hj'
    interval_cases j <;> norm_num <;> nlinarith only [h1,h2,h3,u4,u5,u6,v7,hq,hsec]
  · nlinarith only [v7]

theorem geometric_means {K : Kernel V} (hr : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hc : ∀ i j, K i j + K j i = 2) (hq : 5/16 ≤ degreeVariance K) (n : ℕ) (hn : 0<n) :
    mean K true n ≤ (0.798:ℝ)^(n-1) := by
  obtain ⟨hp, hcut⟩ := prefix_eight hr hc hq
  apply geometric_of_prefix hr true (N := 8) (by norm_num) (by norm_num) _ _ n hn
  · intro j hj hj'; rw [mean_eq_mass]; exact hp j hj hj'
  · simpa [mean_eq_mass] using hcut

theorem long_segments {K : Kernel V} (hr : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hc : ∀ i j, K i j + K j i = 2) (hq : 5/16 ≤ degreeVariance K) (b : Bool)
    (n : ℕ) (hn : 8 ≤ n) (f : V → ℝ) :
    rms (applyWord K (List.replicate n b) f) ≤ (0.87:ℝ)^((n:ℝ)-ShortGram.P)*rms f :=
  all_high_blocks hr (geometric_means hr hc hq) b n hn f

#print axioms geometric_means
#print axioms long_segments
end
end ChenLin.HighVarianceMeans
