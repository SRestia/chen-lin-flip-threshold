import RegularSegments
import ShortGram

/-! Geometric propagation of consistently oriented path means and a Schur
tail bound. All inequalities below refer to finite-host transfer kernels. -/

namespace ChenLin.GeometricTail
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def power (K : V → V → ℝ) (b : Bool) : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | t+1, f => fun i => avg fun j => step K b i j * power K b t f j

def mean (K : V → V → ℝ) (b : Bool) (t : ℕ) : ℝ := avg (power K b t (fun _ => 1))

omit [Nonempty V] in
private theorem power_word (K : V → V → ℝ) (b : Bool) (t : ℕ) (f : V → ℝ) :
    power K b t f = applyWord K (List.replicate t b) f := by
  induction t with
  | zero => rfl
  | succ t ih => simp [power, List.replicate_succ, applyWord, ih]

omit [Nonempty V] in
private theorem power_add (K : V → V → ℝ) (b : Bool) (t s : ℕ) (f : V → ℝ) :
    power K b (t+s) f = power K b t (power K b s f) := by
  induction t with
  | zero => simp [power]
  | succ t ih => simp [Nat.succ_add, power, ih]

omit [Fintype V] [Nonempty V] in
private theorem step_range {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (i j : V) : step K b i j ∈ Set.Icc 0 2 := by cases b <;> simp [step, h]

omit [Nonempty V] in
private theorem power_nonneg {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t : ℕ) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (i : V) : 0 ≤ power K b t f i := by
  induction t generalizing i with
  | zero => exact hf i
  | succ t ih => exact average_nonneg (fun j => mul_nonneg (step_range h b i j).1 (ih j))

omit [Nonempty V] in
private theorem power_mono {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t : ℕ) {f g : V → ℝ} (hfg : ∀ i, f i ≤ g i) (i : V) :
    power K b t f i ≤ power K b t g i := by
  induction t generalizing i with
  | zero => exact hfg i
  | succ t ih => exact average_mono (fun j => mul_le_mul_of_nonneg_left (ih j) (step_range h b i j).1)

omit [Nonempty V] in
private theorem power_scale (K : V → V → ℝ) (b : Bool) (t : ℕ) (r : ℝ) (f : V → ℝ) (i : V) :
    power K b t (fun j => r*f j) i = r*(power K b t f i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [power, ih]
    simp_rw [mul_left_comm (step K b i _) r, avg_scale]

omit [Nonempty V] in
theorem row_bound {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t : ℕ) (i : V) : power K b (t+1) (fun _ => 1) i ≤ 2*mean K b t := by
  change avg _ ≤ _
  rw [mean, ← avg_scale]
  apply average_mono
  intro j
  exact mul_le_mul_of_nonneg_right (step_range h b i j).2 (power_nonneg h b t _ (fun _ => zero_le_one) j)

theorem cut_bound {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t s : ℕ) : mean K b (t+(s+1)) ≤ 2 * mean K b s * mean K b t := by
  unfold mean
  rw [power_add]
  calc
    _ ≤ avg (fun i => power K b t (fun _ => 2*mean K b s*1) i) := by
      apply average_mono
      exact power_mono h b t (fun j => by simpa using row_bound h b s j)
    _ = _ := by simp only [power_scale, avg_scale, mean]

/-- All indices beyond a finite certificate follow by strong induction
using a single removed edge, including the boundary n=N. -/
theorem geometric_of_prefix {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {N : ℕ} (hN : 0 < N)
    (hs : ∀ j, 0<j → j<N → mean K b j ≤ r^(j-1))
    (hc : 2*mean K b (N-1) ≤ r^N) (n : ℕ) (hn : 0<n) : mean K b n ≤ r^(n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n<N
    · exact hs n hn hlt
    · have eqn : n-N+((N-1)+1) = n := by omega
      have hh := cut_bound h b (n-N) (N-1)
      rw [eqn] at hh
      have hpos : 0 ≤ mean K b (n-N) := average_nonneg (power_nonneg h b _ _ (fun _ => zero_le_one))
      calc
        _ ≤ r^N * mean K b (n-N) := hh.trans (mul_le_mul_of_nonneg_right hc hpos)
        _ ≤ r^(n-1) := by
          rcases eq_or_lt_of_le (Nat.le_of_not_gt hlt) with rfl | hgt
          · simp only [Nat.sub_self, mean, power, avg_const, mul_one]
            exact pow_le_pow_of_le_one hr.1.le hr.2 (by omega)
          · have htail := ih (n-N) (by omega) (by omega)
            have hp := mul_le_mul_of_nonneg_left htail (pow_nonneg hr.1.le N)
            rwa [← pow_add, show N+(n-N-1) = n-1 by omega] at hp

/-- The (t+1)-edge kernel with both endpoint types fixed. -/
def edgeKernel (K : V → V → ℝ) (b : Bool) : ℕ → V → V → ℝ
  | 0 => step K b
  | t+1 => fun i j => avg fun z => step K b i z * edgeKernel K b t z j

omit [Nonempty V] in
private theorem matrix_assoc (K L : V → V → ℝ) (f : V → ℝ) (i : V) :
    avg (fun j => (avg fun z => K i z * L z j) * f j) =
      avg (fun z => K i z * avg (fun j => L z j * f j)) := by
  have hx (j : V) : (avg fun z => K i z * L z j) * f j =
      avg (fun z => K i z * (L z j * f j)) := by
    rw [mul_comm, ← avg_scale]
    apply congrArg avg
    funext z; ring
  simp_rw [hx]
  rw [average_swap (fun j z => K i z * (L z j * f j))]
  simp

omit [Nonempty V] in
private theorem matrix_power (K : V → V → ℝ) (b : Bool) (t : ℕ) (f : V → ℝ) (i : V) :
    avg (fun j => edgeKernel K b t i j * f j) = power K b (t+1) f i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change avg (fun j => (avg fun z => step K b i z * edgeKernel K b t z j) * f j) = _
    rw [matrix_assoc, power]
    simp_rw [ih]

omit [Nonempty V] in
private theorem matrix_nonneg {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t : ℕ) (i j : V) : 0 ≤ edgeKernel K b t i j := by
  induction t generalizing i with
  | zero => exact (step_range h b i j).1
  | succ t ih => exact average_nonneg fun z => mul_nonneg (step_range h b i z).1 (ih z)

omit [Nonempty V] in
private theorem right_step (K : V → V → ℝ) (b : Bool) (t : ℕ) (i j : V) :
    edgeKernel K b (t+1) i j = avg fun z => edgeKernel K b t i z * step K b z j := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    change (avg fun z => step K b i z * edgeKernel K b (t+1) z j) = _
    conv_lhs => simp only [ih]
    exact (matrix_assoc (step K b) (edgeKernel K b t) (fun z => step K b z j) i).symm

omit [Nonempty V] in
private theorem reverse_kernel (K : V → V → ℝ) (b : Bool) (t : ℕ) (i j : V) :
    edgeKernel K (!b) t j i = edgeKernel K b t i j := by
  induction t generalizing i j with
  | zero => cases b <;> rfl
  | succ t ih =>
    rw [right_step K b t i j]
    change (avg fun z => step K (!b) j z * edgeKernel K (!b) t z i) = _
    simp_rw [ih]; apply congrArg avg; funext z; cases b <;> apply mul_comm

omit [Nonempty V] in
theorem mean_reverse (K : V → V → ℝ) (b : Bool) (t : ℕ) : mean K (!b) t = mean K b t := by
  cases t with
  | zero => rfl
  | succ t =>
    change avg (fun i => power K (!b) (t+1) (fun _ => 1) i) = avg (fun i => power K b (t+1) (fun _ => 1) i)
    simp_rw [← matrix_power, mul_one, reverse_kernel]
    exact average_swap (fun i j => edgeKernel K b t j i)

private theorem schur_rows_cols (M : V → V → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (r : ℝ) (hr : 0 ≤ r) (hrow : ∀ i, avg (M i) ≤ r) (hcol : ∀ j, avg (fun i => M i j) ≤ r)
    (f : V → ℝ) : rms (fun i => avg (fun j => M i j * f j)) ≤ r * rms f := by
  let Af := fun i => avg fun j => M i j*f j
  let Ef := fun i => avg fun j => M i j*(f j)^2
  have hE (i : V) : 0 ≤ Ef i := average_nonneg fun j => mul_nonneg (hM i j) (sq_nonneg _)
  have hJ (i : V) : (Af i)^2 ≤ r * Ef i := by
    have hv := average_nonneg (f := fun j => M i j * (f j - Af i / r)^2)
      (fun j => mul_nonneg (hM i j) (sq_nonneg _))
    by_cases hz : r = 0
    · have hr0 : avg (M i) = 0 := le_antisymm ((hrow i).trans (le_of_eq hz)) (average_nonneg (hM i))
      have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hh := (div_eq_zero_iff.mp hr0).resolve_right hc
      have hm (j : V) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hM i j)).mp hh j (Finset.mem_univ j)
      simp [Af,hz,hm]
    · have hp (j : V) : M i j * (f j - Af i / r)^2 =
          M i j*(f j)^2 + (-2*(Af i/r))*(M i j*f j) + (Af i/r)^2*M i j := by ring
      simp_rw [hp] at hv
      simp only [avg_add,avg_scale] at hv
      change 0 ≤ Ef i + (-2*(Af i/r))*Af i + (Af i/r)^2*avg (M i) at hv
      have hh := mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (Af i/r))
      have hb : 0 ≤ Ef i + (-2*(Af i/r))*Af i + (Af i/r)^2*r := by linarith only [hv,hh]
      field_simp at hb
      nlinarith [show 0<r from lt_of_le_of_ne hr (Ne.symm hz)]
  have hsum : avg Ef ≤ r*avg (fun j => (f j)^2) := by
    dsimp [Ef]
    rw [average_swap (fun i j => M i j * (f j)^2), ← avg_scale]
    apply average_mono
    intro j
    simp_rw [mul_comm (M _ _) ((f _)^2), avg_scale]
    nlinarith [mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (f j))]
  have hf0 : 0 ≤ avg (fun j => (f j)^2) := average_nonneg fun j => sq_nonneg _
  have hs := average_mono hJ
  rw [avg_scale] at hs
  have hA0 : 0 ≤ avg (fun i => (Af i)^2) := average_nonneg fun i => sq_nonneg _
  have hfin := hs.trans (mul_le_mul_of_nonneg_left hsum hr)
  change Real.sqrt (avg (fun i => Af i*Af i)) ≤ r*Real.sqrt (avg fun i => f i*f i)
  simp_rw [← sq]
  nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hf0, Real.sqrt_nonneg (avg (fun i => (Af i)^2)),
    mul_nonneg hr (Real.sqrt_nonneg (avg (fun i => (f i)^2))),
    congrArg (fun u : ℝ => r^2 * u) (Real.sq_sqrt hf0)]

theorem power_schur {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (b : Bool) (t : ℕ) (f : V → ℝ) :
    rms (applyWord K (List.replicate (t+1) b) f) ≤ 2*mean K true t * rms f := by
  have hr (b' : Bool) (i : V) : avg (edgeKernel K b' t i) ≤ 2*mean K true t := by
    have hh := row_bound h b' t i
    rw [← matrix_power] at hh
    simp only [mul_one] at hh
    cases b'
    · simpa using hh.trans_eq (congrArg (fun z : ℝ => 2*z) (mean_reverse K true t))
    · exact hh
  have hc (j : V) : avg (fun i => edgeKernel K b t i j) ≤ 2*mean K true t := by
    simp_rw [← reverse_kernel K b t _ j]
    exact hr _ j
  rw [← power_word]
  change rms (power K b (t+1) f) ≤ _
  have hm : power K b (t+1) f = fun i => avg (fun j => edgeKernel K b t i j*f j) := funext fun i => (matrix_power K b t f i).symm
  rw [hm]
  have hmass : 0 ≤ mean K true t := average_nonneg (power_nonneg h true t _ (fun _ => zero_le_one))
  exact schur_rows_cols _ (matrix_nonneg h b t) _ (by linarith) (hr b) hc f

private theorem eighth_block : 2*(0.798:ℝ)^6 ≤ (0.87:ℝ)^((8:ℝ)-ShortGram.P) := by
  have hq : 2*(0.798:ℝ)^6 ≤ (0.87:ℝ)^((116:ℝ)/25) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<25)).1
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (0.87:ℝ))]
    norm_num
  exact hq.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by linarith [ShortGram.constants.2.2.1]))

/-- The rational certificate for the mean sequence supplies the only host
input to this tail theorem. Its numerical check at t=8 is internal to Lean. -/
theorem all_high_blocks {K : V → V → ℝ} (h : ∀ i j, K i j ∈ Set.Icc 0 2)
    (hm : ∀ n, 0<n → mean K true n ≤ (0.798:ℝ)^(n-1)) (b : Bool)
    (n : ℕ) (hn : 8 ≤ n) (f : V → ℝ) :
    rms (applyWord K (List.replicate n b) f) ≤ (0.87:ℝ)^((n:ℝ)-ShortGram.P)*rms f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := power_schur h b (7+k) f
  rw [show 7+k+1 = 8+k by omega] at hh
  have halpha := hm (7+k) (by omega)
  rw [show 7+k-1 = 6+k by omega, pow_add] at halpha
  have hscale := mul_le_mul eighth_block
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.798) (by norm_num : (0.798:ℝ) ≤ 0.87) k)
    (by positivity) (by positivity)
  have he : (0.87:ℝ)^((8:ℝ)-ShortGram.P) * (0.87:ℝ)^k = (0.87:ℝ)^(((8+k : ℕ):ℝ)-ShortGram.P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [he] at hscale
  have htrace : 2 * mean K true (7+k) ≤ (0.87:ℝ)^(((8+k : ℕ):ℝ)-ShortGram.P) := by
    linarith only [halpha, hscale]
  exact hh.trans (mul_le_mul_of_nonneg_right htrace (Real.sqrt_nonneg _))

#print axioms all_high_blocks
#print axioms geometric_of_prefix
#print axioms power_schur
end
end ChenLin.GeometricTail




