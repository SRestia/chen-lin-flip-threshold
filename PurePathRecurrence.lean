import RegularSegments

/-! The finite centered transfer for a consistently directed path. All averages
use the uniform probability measure on the finite types. -/

namespace ChenLin.PurePath
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

abbrev Kernel (V : Type*) := V → V → ℝ

def bias (K : Kernel V) (i : V) := avg (K i) - 1
def block (K : Kernel V) (i j : V) := K i j - 1 - bias K i + bias K j
def applyK (K : Kernel V) (v : V → ℝ) (i : V) := avg fun j => K i j * v j
def pair (u v : V → ℝ) := avg fun i => u i * v i
def profile (K : Kernel V) (n : ℕ) := applyWord K (List.replicate n true) (fun _ => 1)
def mass (K : Kernel V) (n : ℕ) := avg (profile K n)
def centered (K : Kernel V) (n : ℕ) (i : V) := profile K n i - mass K n

omit [Nonempty V] in
theorem avg_sub (f g : V → ℝ) : avg (fun i => f i-g i) = avg f - avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

omit [Nonempty V] in
theorem avg_right (f : V → ℝ) (c : ℝ) : avg (fun i => f i*c) = avg f*c := by
  simp [avg,← Finset.sum_mul,div_mul_eq_mul_div]

theorem bias_mean {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) : avg (bias K) = 0 := by
  have ht : avg (fun i => avg (fun j => K i j + K j i)) = 2 := by simp_rw [hc]; simp
  simp only [avg_add, ← average_swap K] at ht
  unfold bias
  rw [avg_sub, avg_const]
  linarith

omit [Nonempty V] in
theorem block_skew {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (i j : V) :
    block K i j = - block K j i := by unfold block; linarith [hc i j]

theorem block_row {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (i : V) :
    avg (block K i) = 0 := by
  unfold block
  simp only [avg_add, avg_sub, avg_const, bias_mean hc]
  unfold bias
  ring

theorem block_mean {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (v : V → ℝ) :
    avg (applyK (block K) v) = 0 := by
  unfold applyK
  rw [average_swap (fun i j => block K i j * v j)]
  have hi (j : V) : avg (fun i => block K i j * v j) = 0 := by
    simp_rw [block_skew hc _ j,neg_mul]
    rw [show (fun i => -(block K j i * v j)) = (fun i => (-1 : ℝ)*(block K j i * v j)) by funext i; ring]
    rw [avg_scale,avg_right,block_row hc]
    ring
  simp_rw [hi,avg_const]

theorem block_quadratic_zero {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (v : V → ℝ) :
    pair v (applyK (block K) v) = 0 := by
  let F := fun i j => v i * (block K i j * v j)
  have he : ∀ i j, F j i = -1 * F i j := by
    intro i j
    simp only [F, block_skew hc j i]
    ring
  have htwist (j : V) : avg (fun i => F i j) = (-1) * avg (F j) := by
    calc
      _ = avg (fun i => (-1 : ℝ) * F j i) := congrArg avg (funext fun i => he j i)
      _ = _ := avg_scale _ _
  have h := average_swap F
  simp_rw [htwist, avg_scale] at h
  have hx : pair v (applyK (block K) v) = avg (fun i => avg (F i)) := by
    simp [pair,applyK,F]
  rw [hx]
  linarith only [h]

theorem step_formula {K : Kernel V} (v : V → ℝ) (hv : avg v = 0) (a : ℝ) (i : V) :
    applyK K (fun j => a + v j) i =
      a - pair (bias K) v + (a*bias K i + applyK (block K) v i) := by
  have he (j : V) : K i j * (a + v j) =
      a*K i j + (1 + bias K i)*v j - bias K j * v j + block K i j * v j := by unfold block; ring
  unfold applyK pair
  simp_rw [he]
  simp only [avg_add, avg_sub, avg_scale,hv,mul_zero,add_zero]
  unfold bias
  ring

omit [Nonempty V] in
private theorem next_profile (K : Kernel V) (n : ℕ) : profile K (n+1) = applyK K (profile K n) := by
  funext i
  simp [profile, List.replicate_succ, applyWord, step,applyK]

theorem recurrence {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (n : ℕ) :
    mass K (n+1) = mass K n - pair (bias K) (centered K n) ∧
      centered K (n+1) = fun i => mass K n * bias K i + applyK (block K) (centered K n) i := by
  have hzero : avg (centered K n) = 0 := by
    change avg (fun i => profile K n i - mass K n) = 0
    rw [avg_sub,avg_const]
    exact sub_self _
  have split : profile K n = fun i => mass K n + centered K n i := by funext i; simp [centered]
  have hprof (i : V) : profile K (n+1) i =
      mass K n - pair (bias K) (centered K n) +
        (mass K n * bias K i + applyK (block K) (centered K n) i) := by
    rw [next_profile]
    conv_lhs => rw [split]
    exact step_formula _ hzero _ _
  have hmass : mass K (n+1) = mass K n - pair (bias K) (centered K n) := by
    change avg (profile K (n+1)) = _
    rw [funext hprof]
    simp only [avg_add,avg_const,avg_scale,bias_mean hc,block_mean hc,mul_zero,add_zero]
  refine ⟨hmass,?_⟩
  funext i
  change profile K (n+1) i - mass K (n+1) = _
  rw [hprof,hmass]
  ring

theorem initial_masses {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) :
    mass K 0 = 1 ∧ mass K 1 = 1 ∧
      mass K 2 = 1 - degreeVariance K ∧ mass K 3 = 1 - 2*degreeVariance K := by
  have h0 : mass K 0 = 1 := by simp [mass,profile,applyWord]
  have v0 : centered K 0 = fun _ => 0 := by funext i; simp [centered,profile,applyWord,h0]
  have h1 := recurrence hc 0
  simp [h0,v0,pair,applyK] at h1
  have hb : pair (bias K) (bias K) = degreeVariance K := by simp [pair,bias,degreeVariance,pow_two]
  have h2 := recurrence hc 1
  rw [h1.1,h1.2,hb] at h2
  have h3 := (recurrence hc 2).1
  rw [h2.1,h2.2] at h3
  have hp : pair (bias K) (fun i => 1*bias K i + applyK (block K) (bias K) i) = degreeVariance K := by
    simp only [one_mul,pair,mul_add,avg_add]
    change pair (bias K) (bias K) + pair (bias K) (applyK (block K) (bias K)) = _
    rw [hb,block_quadratic_zero hc,add_zero]
  rw [hp] at h3
  exact ⟨h0,h1.1,h2.1,by linarith only [h3]⟩

/-- The signed adjoint identity in the uniform inner product. -/
theorem block_adjoint {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (u v : V → ℝ) :
    pair u (applyK (block K) v) = -pair (applyK (block K) u) v := by
  let F := fun i j => u i * (block K i j * v j)
  have h₁ : pair u (applyK (block K) v) = avg (fun i => avg (F i)) := by simp [pair,applyK,F]
  have h₂ (j : V) : avg (fun i => F i j) = (-v j) * applyK (block K) u j := by
    have hpoly (i : V) : F i j = (-v j) * (block K j i * u i) := by
      unfold F
      rw [block_skew hc i j]
      ring
    simp only [hpoly,avg_scale,applyK]
  rw [h₁, average_swap F]
  simp_rw [h₂]
  unfold pair
  have he (i : V) : (-v i) * applyK (block K) u i = (-1 : ℝ)*(applyK (block K) u i * v i) := by ring
  simp_rw [he, avg_scale, neg_one_mul]

private theorem applyK_add (K : Kernel V) (u v : V → ℝ) :
    applyK K (fun j => u j + v j) = fun i => applyK K u i + applyK K v i := by
  funext i
  simp [applyK,mul_add]

private theorem applyK_scale (K : Kernel V) (a : ℝ) (v : V → ℝ) :
    applyK K (fun j => a * v j) = fun i => a * applyK K v i := by
  funext i
  simp only [applyK, mul_left_comm (K i _) a,avg_scale]

def powerVector (K : Kernel V) (v : V → ℝ) : ℕ → V → ℝ
  | 0 => v
  | r+1 => applyK K (powerVector K v r)

private theorem transfer_pair (K : Kernel V) (hc : ∀ i j, K i j + K j i = 2)
    (u v : V → ℝ) (r s : ℕ) :
    pair u (powerVector (block K) v (r+s)) =
      (-1:ℝ)^r * pair (powerVector (block K) u r) (powerVector (block K) v s) := by
  induction r generalizing u with
  | zero => simp [powerVector]
  | succ r ih =>
    rw [Nat.succ_add, powerVector, block_adjoint hc, ih (applyK (block K) u), pow_succ]
    have comm (a : V → ℝ) (m : ℕ) :
        powerVector (block K) (applyK (block K) a) m = powerVector (block K) a (m+1) := by
      induction m with
      | zero => rfl
      | succ m hm => exact congrArg (applyK (block K)) hm
    rw [comm]
    ring

/-- Odd powers contribute zero; even powers give signed squares. This
removes the need to choose eigenvectors when computing individual moments. -/
theorem power_pair_parity {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (v : V → ℝ) (r : ℕ) :
    pair v (powerVector (block K) v (2*r)) =
      (-1:ℝ)^r * pair (powerVector (block K) v r) (powerVector (block K) v r) ∧
    pair v (powerVector (block K) v (2*r+1)) = 0 := by
  constructor
  · simpa only [two_mul] using transfer_pair K hc v v r r
  · rw [show 2*r+1 = r+(r+1) by omega, transfer_pair K hc v v r (r+1),
      powerVector, block_quadratic_zero hc,mul_zero]

/-- Ordered coefficient convolution. The entries are masses of shorter
directed paths and successive powers of the centered skew block. -/
def history (K : Kernel V) (v : V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | n+1 => fun i => ∑ r ∈ Finset.range (n+1), mass K (n-r) * powerVector (block K) v r i

private theorem applyK_sum {ι : Type*} (K : Kernel V) (t : Finset ι) (v : ι → V → ℝ) :
    applyK K (fun j => ∑ r ∈ t, v r j) = fun i => ∑ r ∈ t, applyK K (v r) i := by
  classical
  funext i
  simp only [applyK,avg,Finset.mul_sum,←Finset.sum_div]
  rw [Finset.sum_comm]

theorem centered_eq_history {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (n : ℕ) :
    centered K n = history K (bias K) n := by
  induction n with
  | zero =>
    funext i
    simp [centered,profile,mass,applyWord,history]
  | succ n ih =>
    rw [(recurrence hc n).2,ih]
    funext i
    cases n with
    | zero => simp [history,powerVector,applyK]
    | succ n =>
      simp only [history]
      rw [Finset.sum_range_succ']
      simp only [powerVector, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,applyK_sum]
      simp_rw [applyK_scale]
      ring

theorem mass_difference {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (n : ℕ) :
    mass K (n+1) - mass K (n+2) =
      ∑ r ∈ Finset.range (n+1), mass K (n-r) * pair (bias K) (powerVector (block K) (bias K) r) := by
  have h := (recurrence hc (n+1)).1
  rw [centered_eq_history hc (n+1)] at h
  rw [h, sub_sub_cancel]
  simp only [history,pair,avg,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  ring

#print axioms power_pair_parity
#print axioms mass_difference

#print axioms recurrence
#print axioms initial_masses

end
end ChenLin.PurePath
