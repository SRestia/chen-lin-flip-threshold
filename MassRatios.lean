import CenteredEnergy

/-! Adjacent directed-path densities for hosts of small degree variance. -/

namespace ChenLin.MassRatios
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower
open ChenLin.PurePath ChenLin.CenteredEnergy
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def moment (K : Kernel V) (j : ℕ) : ℝ :=
  let v := powerVector (block K) (bias K) j
  pair v v

theorem moment_zero (K : Kernel V) : moment K 0 = degreeVariance K := by
  simp [moment,powerVector,pair,bias,degreeVariance,pow_two]

theorem moment_nonneg (K : Kernel V) (j : ℕ) : 0 ≤ moment K j :=
  average_nonneg fun i => mul_self_nonneg _

theorem moment_step {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (j : ℕ) :
    moment K (j+1) ≤ (1/2-degreeVariance K)*moment K j :=
  image_variance_bound hc hr _

/-- The quadratic identity uses a squared norm and holds for every real
shift. In particular it bounds the second moment from below. -/
theorem moment_quadratic {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (j : ℕ) (s : ℝ) :
    0 ≤ moment K j*s^2 - 2*moment K (j+1)*s + moment K (j+2) := by
  let u := powerVector (block K) (bias K) j
  let v := applyK (block K) u
  let w := applyK (block K) v
  have huv : pair u w = -pair v v := block_adjoint hc u v
  have h := average_nonneg (f := fun i => (s*u i+w i)^2) (fun i => sq_nonneg _)
  have he (i : V) : (s*u i+w i)^2 = s^2*(u i*u i)+(2*s)*(u i*w i)+(w i*w i) := by ring
  simp only [he,avg_add,avg_scale] at h
  change 0 ≤ s^2*pair u u+(2*s)*pair u w+pair w w at h
  change 0 ≤ pair u u*s^2-2*pair v v*s+pair w w
  rw [huv] at h
  linarith only [h]

theorem moment_logconvex {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (j : ℕ) :
    (moment K (j+1))^2 ≤ moment K j*moment K (j+2) := by
  have hd := discrim_le_zero (a := moment K j) (b := -2*moment K (j+1)) (c := moment K (j+2))
    (fun x => by nlinarith only [moment_quadratic hc j x])
  unfold discrim at hd
  nlinarith only [hd]

private theorem sum_even_terms (a b : ℕ → ℝ) (he : ∀ j, a (2*j) = b j)
    (ho : ∀ j, a (2*j+1) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), a i = ∑ j ∈ Finset.range (n/2+1), b j := by
  have h (k : ℕ) : ∑ i ∈ Finset.range (2*k), a i = ∑ j ∈ Finset.range k, b j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega, Finset.sum_range_succ,ho,
        Finset.sum_range_succ,he,ih,add_zero,Finset.sum_range_succ]
  rcases (show n=2*(n/2) ∨ n+1=2*(n/2+1) by omega) with hn | hn
  · conv_lhs => rw [hn,Finset.sum_range_succ,h,he]
    rw [Finset.sum_range_succ]
  · rw [hn,h]

theorem mass_difference_alternating {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (n : ℕ) : mass K (n+1)-mass K (n+2) =
    ∑ j ∈ Finset.range (n/2+1), (-1:ℝ)^j * (mass K (n-2*j) * moment K j) := by
  rw [mass_difference hc]
  apply sum_even_terms
  · intro j
    rw [(power_pair_parity hc (bias K) j).1]
    unfold moment
    ring
  · intro j
    rw [(power_pair_parity hc (bias K) j).2,mul_zero]

private theorem alternating_bounds (N : ℕ) (t : ℕ → ℝ)
    (hpos : ∀ j, j ≤ N → 0 ≤ t j)
    (hdec : ∀ j, j < N → t (j+1) ≤ t j) :
    0 ≤ ∑ j ∈ Finset.range (N+1), (-1:ℝ)^j * t j ∧
      ∑ j ∈ Finset.range (N+1), (-1:ℝ)^j * t j ≤ t 0 := by
  induction N generalizing t with
  | zero => simpa using hpos 0 (by omega)
  | succ N ih =>
    specialize ih (fun j => t (j+1)) (fun j hj => hpos (j+1) (by omega))
      (fun j hj => hdec (j+1) (by omega))
    rw [Finset.sum_range_succ']
    have he (j : ℕ) : (-1:ℝ)^(j+1)*t (j+1) = -((-1:ℝ)^j*t (j+1)) := by
      rw [pow_succ]; ring
    simp only [he, Finset.sum_neg_distrib, pow_zero,one_mul]
    constructor <;> linarith [hdec 0 (by omega)]

/-- If the squared centered-block bound fits below g², the path density
decreases and loses at most a factor g at each step. -/
theorem adjacent {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) {g : ℝ} (hg : 0 ≤ g) (h1 : g ≤ 1)
    (hbeta : 1/2-degreeVariance K ≤ g^2) (hq : degreeVariance K ≤ g*(1-g))
    (n : ℕ) : 0 ≤ mass K n ∧ g*mass K n ≤ mass K (n+1) ∧ mass K (n+1) ≤ mass K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [(initial_masses hc).1,(initial_masses hc).2.1] using h1
    | succ n =>
      have hn := ih n (by omega)
      have hn1 : 0 ≤ mass K (n+1) := (mul_nonneg hg hn.1).trans hn.2.1
      let t := fun j => mass K (n-2*j)*moment K j
      have hp (j : ℕ) (_ : j ≤ n/2) : 0 ≤ t j :=
        mul_nonneg (ih (n-2*j) (by omega)).1 (moment_nonneg K j)
      have hm (j : ℕ) (hj : j < n/2) : t (j+1) ≤ t j := by
        let k := n-2*(j+1)
        have hk : k+2=n-2*j := by dsimp [k]; omega
        have hka := ih k (by dsimp [k]; omega)
        have hkb := ih (k+1) (by dsimp [k]; omega)
        have hpow : g^2 * mass K k ≤ mass K (k+2) := by
          nlinarith only [mul_le_mul_of_nonneg_left hka.2.1 hg,hkb.2.1]
        have hmom := (moment_step hc hr j).trans
          (mul_le_mul_of_nonneg_right hbeta (moment_nonneg K j))
        change mass K k * moment K (j+1) ≤ mass K (n-2*j)*moment K j
        rw [←hk]
        calc
          _ ≤ mass K k * (g^2 * moment K j) := mul_le_mul_of_nonneg_left hmom hka.1
          _ = g^2 * mass K k * moment K j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow (moment_nonneg K j)
      have hb := alternating_bounds (n/2) t hp hm
      change 0 ≤ ∑ j ∈ Finset.range (n/2+1), (-1:ℝ)^j * (mass K (n-2*j)*moment K j) ∧ _ at hb
      have hsum := mass_difference_alternating hc n
      have hdiff : 0 ≤ mass K (n+1)-mass K (n+2) := hsum ▸ hb.1
      have hup : mass K (n+1)-mass K (n+2) ≤ mass K n*degreeVariance K := by
        rw [hsum]
        simpa [t,moment_zero] using hb.2
      have hh := mul_le_mul_of_nonneg_right hn.2.1 (sub_nonneg.mpr h1)
      have hq' := mul_le_mul_of_nonneg_right hq hn.1
      exact ⟨hn1,by nlinarith only [hup,hh,hq'],by linarith only [hdiff]⟩

#print axioms adjacent

def lowerRatio (q : ℝ) := (1+Real.sqrt (1-4*q))/2

theorem adjacent_small_variance {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ≤ 1/4) (n : ℕ) :
    0 ≤ mass K n ∧ lowerRatio (degreeVariance K)*mass K n ≤ mass K (n+1) ∧
      mass K (n+1) ≤ mass K n := by
  let q := degreeVariance K
  have hq0 : 0 ≤ q := average_nonneg fun i => sq_nonneg _
  have hdisc : 0 ≤ 1-4*q := by change q ≤ 1/4 at hq; linarith
  have hs := Real.sq_sqrt hdisc
  have hs0 := Real.sqrt_nonneg (1-4*q)
  have hs1 : Real.sqrt (1-4*q) ≤ 1 := by nlinarith
  change 0 ≤ mass K n ∧ lowerRatio q*mass K n ≤ mass K (n+1) ∧ mass K (n+1) ≤ mass K n
  apply adjacent hc hr
  · unfold lowerRatio; linarith
  · unfold lowerRatio; linarith
  · change 1/2-q ≤ ((1+Real.sqrt (1-4*q))/2)^2; nlinarith
  · change q ≤ ((1+Real.sqrt (1-4*q))/2)*(1-(1+Real.sqrt (1-4*q))/2); nlinarith

#print axioms adjacent_small_variance
end
end ChenLin.MassRatios
