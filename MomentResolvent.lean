import MassRatios
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Exact power series for the means of a consistently directed path and
the signed square residual around an arbitrary reference frequency. -/

namespace ChenLin.MomentResolvent
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.MassRatios PowerSeries
open scoped PowerSeries BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]
abbrev Series := PowerSeries ℝ
def D (K : Kernel V) : Series := mk (mass K)
def evenSeries (f : ℕ → ℝ) : Series := mk fun r =>
  if r%2=0 then (-1:ℝ)^(r/2)*f (r/2) else 0

theorem even_coeff (f : ℕ → ℝ) (j : ℕ) :
    coeff (2*j) (evenSeries f) = (-1:ℝ)^j * f j := by simp [evenSeries]

theorem odd_coeff (f : ℕ → ℝ) (j : ℕ) :
    coeff (2*j+1) (evenSeries f) = 0 := by simp [evenSeries,Nat.add_mod]

theorem even_shift (f : ℕ → ℝ) :
    evenSeries f = C (f 0) - X^2 * evenSeries (fun j => f (j+1)) := by
  ext n
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
  · generalize n/2=k at hn
    subst n
    cases k with
    | zero => simp [evenSeries,coeff_X_pow_mul']
    | succ k =>
      rw [even_coeff,map_sub,coeff_C,show 2*(k+1)=2*k+2 by omega,coeff_X_pow_mul,even_coeff]
      simp [pow_succ]
  · generalize n/2=k at hn
    subst n
    rw [odd_coeff,map_sub,coeff_C,coeff_X_pow_mul']
    cases k with
    | zero => norm_num
    | succ k =>
      rw [if_neg (by omega), if_pos (by omega), show 2*(k+1)+1-2=2*k+1 by omega,odd_coeff,sub_zero]

theorem generating_identity {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) :
    (1-X+X^2*evenSeries (moment K))*D K = 1 := by
  let a := evenSeries (moment K)
  have hcoeff (r : ℕ) : coeff r a = pair (bias K) (powerVector (block K) (bias K) r) := by
    rcases (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega) with h | h
    · generalize r/2=k at h; subst r
      exact (even_coeff _ k).trans (power_pair_parity hc _ k).1.symm
    · generalize r/2=k at h; subst r
      exact (odd_coeff _ k).trans (power_pair_parity hc _ k).2.symm
  change (1-X+X^2*a)*D K = 1
  rw [add_mul,sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp [D,(initial_masses hc).1,coeff_X_pow_mul']
  | succ n =>
    cases n with
    | zero => simp [D,(initial_masses hc).1,(initial_masses hc).2.1,coeff_X_pow_mul',coeff_succ_X_mul,coeff_one]
    | succ n =>
      have he (n : ℕ) : coeff n (a*D K) =
          ∑ r ∈ Finset.range (n+1), mass K (n-r)*pair (bias K) (powerVector (block K) (bias K) r) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        apply Finset.sum_congr rfl
        intro r _
        simp [D,hcoeff,mul_comm]
      have hconv := coeff_X_pow_mul (a*D K) 2 n
      change coeff (n+1+1) (X^2*(a*D K)) = _ at hconv
      simp only [map_add,map_sub,coeff_succ_X_mul,hconv,he,
        coeff_one,Nat.succ_ne_zero,if_false]
      simp only [D,coeff_mk]
      linarith only [mass_difference hc n]

def residual (K : Kernel V) (s : ℝ) (j : ℕ) :=
  (s^2)*moment K j - (2*s)*moment K (j+1) + moment K (j+2)

private theorem even_residual (K : Kernel V) (s : ℝ) :
    evenSeries (residual K s) = C (s^2) * evenSeries (moment K)
      - C (2*s) * evenSeries (fun j => moment K (j+1))
      + evenSeries (fun j => moment K (j+2)) := by
  ext n
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
  · generalize n/2=j at hn; subst n
    simp only [map_add,map_sub,coeff_C_mul,even_coeff,residual]
    ring
  · generalize n/2=j at hn; subst n
    simp only [map_add,map_sub,coeff_C_mul,odd_coeff,mul_zero,sub_zero,add_zero]

/-- Second-order expansion of the exact centered kernel series. -/
theorem shifted_moments (K : Kernel V) (s : ℝ) :
    (1+C s*X^2)^2*evenSeries (moment K) =
      C (degreeVariance K) + X^2*C (2*s*degreeVariance K - moment K 1) +
        X^4*evenSeries (residual K s) := by
  let m := moment K
  let A := evenSeries m
  let B := evenSeries (fun j => m (j+1))
  let E := evenSeries (fun j => m (j+2))
  have h₀ : A = C (degreeVariance K)-X^2*B := by simpa [A,B,m,moment_zero] using even_shift m
  have h₁ : B = C (moment K 1)-X^2*E := even_shift (fun j => m (j+1))
  rw [even_residual]
  change (1+C s*X^2)^2*A = _ + X^4*(C (s^2)*A-C (2*s)*B+E)
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  linear_combination (1+2*C s*X^2)*h₀ - X^2*h₁

private def shiftedVector (K : Kernel V) (s : ℝ) (j : ℕ) : V → ℝ :=
  fun i => s*powerVector (block K) (bias K) j i + powerVector (block K) (bias K) (j+2) i

private theorem shifted_energy {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (s : ℝ) (j : ℕ) :
    residual K s j = pair (shiftedVector K s j) (shiftedVector K s j) := by
  let u := powerVector (block K) (bias K) j
  let v := applyK (block K) u
  let w := applyK (block K) v
  have huw : pair u w = -pair v v := block_adjoint hc u v
  have he (i : V) : (s*u i+w i)*(s*u i+w i) = s^2*(u i*u i)+(2*s)*(u i*w i)+w i*w i := by ring
  change s^2 * pair u u - 2*s*pair v v + pair w w = avg fun i => (s*u i+w i)*(s*u i+w i)
  simp only [he,avg_add,avg_scale]
  change _ = s^2*pair u u+2*s*pair u w+pair w w
  rw [huw]; ring

private theorem shifted_next (K : Kernel V) (s : ℝ) (j : ℕ) :
    shiftedVector K s (j+1) = applyK (block K) (shiftedVector K s j) := by
  funext i
  have he (k : V) : block K i k * shiftedVector K s j k =
      s*(block K i k*powerVector (block K) (bias K) j k)+
        block K i k*powerVector (block K) (bias K) (j+2) k := by unfold shiftedVector; ring
  change _ = avg fun k => block K i k*shiftedVector K s j k
  simp only [he,avg_add,avg_scale]
  rfl

theorem residual_bounds {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (s : ℝ) (j : ℕ) :
    0 ≤ residual K s j ∧ residual K s j ≤
      (1/2-degreeVariance K)^j *
        (s^2*degreeVariance K + (1/2-degreeVariance K-2*s)*moment K 1) := by
  constructor
  · rw [shifted_energy hc]; exact average_nonneg fun i => mul_self_nonneg _
  · induction j with
    | zero =>
      have hh := moment_step hc hr 1
      simp only [residual,moment_zero,pow_zero,one_mul,Nat.zero_add]
      linarith only [hh]
    | succ j ih =>
      have h := ChenLin.CenteredEnergy.image_variance_bound hc hr (shiftedVector K s j)
      rw [←shifted_next,←shifted_energy hc,←shifted_energy hc] at h
      have hβ : 0 ≤ 1/2-degreeVariance K := by linarith [degreeVariance_le_third hr hc]
      rw [pow_succ]
      nlinarith only [h,mul_le_mul_of_nonneg_left ih hβ]

def unitQuadratic (s : ℝ) : Series := 1+C s*X^2
def cubic (q s : ℝ) : Series := (1-X)*unitQuadratic s + C q*X^2
def refA (q s : ℝ) : Series := (cubic q s)⁻¹
def refC (q s : ℝ) : Series := refA q s*(unitQuadratic s)⁻¹
def atom (q s : ℝ) : Series := unitQuadratic s*refA q s

theorem cubic_refA (q s : ℝ) : cubic q s * refA q s = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [cubic,unitQuadratic]

theorem quad_refC (q s : ℝ) : unitQuadratic s * refC q s = refA q s := by
  have h : unitQuadratic s * (unitQuadratic s)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [unitQuadratic]
  rw [refC,mul_left_comm,h,mul_one]

/-- Exact perturbation about a rationally selectable pair of parameters.
Only the scalar deviations and the nonnegative shifted moments remain on
the right. This identity is valid for every finite complete kernel. -/
theorem frozen_comparison {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (q₀ s : ℝ) :
    D K = atom q₀ s -
      X^2*(C (degreeVariance K-q₀)*(refA q₀ s*D K)) +
      X^4*(C (moment K 1-s*degreeVariance K)*(refC q₀ s*D K)) -
      X^6*(evenSeries (residual K s)*(refC q₀ s*D K)) := by
  let U := unitQuadratic s
  let T := cubic q₀ s
  let A := refA q₀ s
  let B := refC q₀ s
  let M := evenSeries (moment K)
  let J := evenSeries (residual K s)
  let F := D K
  let q : Series := C (degreeVariance K)
  let v : Series := C s
  let p : Series := C q₀
  let m : Series := C (moment K 1)
  have hgen : (1-X+X^2*M)*F = 1 := generating_identity hc
  have hm : U^2*M = q + X^2*(2*v*q-m) + X^4*J := by
    simpa only [U,unitQuadratic,M,J,q,v,m,map_sub,map_mul,map_ofNat] using shifted_moments K s
  have hTA : T*A = 1 := cubic_refA q₀ s
  have hUB : U*B = A := quad_refC q₀ s
  have hU : U = 1+v*X^2 := rfl
  have hT : T = (1-X)*U+p*X^2 := rfl
  have hbase : T*U*F + X^2*(q-p)*U*F - X^4*(m-v*q)*F + X^6*J*F = U^2 := by
    rw [hT]
    linear_combination U^2*hgen - X^2*F*hm + X^2*q*F*hU
  simp only [atom,map_sub,map_mul]
  change F = U*A-X^2*((q-p)*(A*F))+X^4*((m-v*q)*(B*F))-X^6*(J*(B*F))
  linear_combination B*hbase + (U-X^2*(q-p)*F-T*F)*hUB - F*hTA

#print axioms generating_identity
#print axioms frozen_comparison
#print axioms residual_bounds

def lag (k : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ := if k ≤ n then f (n-k) else 0
def convolve (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), f i*g (n-i)
def evenSeq (f : ℕ → ℝ) (r : ℕ) : ℝ := if r%2=0 then (-1:ℝ)^(r/2)*f (r/2) else 0
def seq (S : Series) (n : ℕ) : ℝ := coeff n S

theorem seq_add (A B : Series) (n : ℕ) : seq (A+B) n = seq A n + seq B n := map_add _ _ _
theorem seq_sub (A B : Series) (n : ℕ) : seq (A-B) n = seq A n - seq B n := map_sub _ _ _

theorem seq_product (A B : Series) : seq (A*B) = convolve (seq A) (seq B) := by
  funext n
  simp [seq,convolve,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem seq_lag (k : ℕ) (A : Series) : seq (X^k * A) = lag k (seq A) := by
  funext n
  exact coeff_X_pow_mul' A k n

theorem seq_scale (c : ℝ) (A : Series) (n : ℕ) : seq (C c * A) n = c*seq A n :=
  coeff_C_mul _ _ _

theorem refA_rec (q s : ℝ) (n : ℕ) :
    seq (refA q s) n = (if n=0 then 1 else 0) +
      lag 1 (seq (refA q s)) n - (q+s)*lag 2 (seq (refA q s)) n +
      s*lag 3 (seq (refA q s)) n := by
  let A := refA q s
  have hp : cubic q s*A = A-X^1*A+C (q+s)*(X^2*A)-C s*(X^3*A) := by
    unfold cubic unitQuadratic; rw [map_add]; ring
  have h := congrArg (fun S : Series => seq S n) (cubic_refA q s)
  change seq (cubic q s*A) n = _ at h
  rw [hp] at h
  have h1 : seq 1 n = if n=0 then 1 else 0 := coeff_one n
  simp only [seq_sub,seq_add,h1,seq_scale,seq_lag] at h
  change seq A n = _
  linarith only [h]

theorem refC_rec (q s : ℝ) (n : ℕ) :
    seq (refC q s) n = seq (refA q s) n - s*lag 2 (seq (refC q s)) n := by
  have h := congrArg (coeff n) (quad_refC q s)
  simp only [unitQuadratic,add_mul,one_mul,mul_assoc,map_add,coeff_C_mul] at h
  change seq (refC q s) n+s*seq (X^2*refC q s) n = seq (refA q s) n at h
  rw [seq_lag] at h
  linarith only [h]

theorem atom_rec (q s : ℝ) (n : ℕ) :
    seq (atom q s) n = seq (refA q s) n + s*lag 2 (seq (refA q s)) n := by
  simp only [atom,unitQuadratic,add_mul,one_mul,mul_assoc,seq,map_add,coeff_C_mul]
  rw [←seq_lag]; rfl

theorem frozen_coefficients {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (q₀ s : ℝ) (n : ℕ) :
    mass K n = seq (atom q₀ s) n -
      (degreeVariance K-q₀) * lag 2 (convolve (seq (refA q₀ s)) (mass K)) n +
      (moment K 1-s*degreeVariance K) * lag 4 (convolve (seq (refC q₀ s)) (mass K)) n -
      lag 6 (convolve (evenSeq (residual K s)) (convolve (seq (refC q₀ s)) (mass K))) n := by
  have h := congrArg (fun S : Series => seq S n) (frozen_comparison hc q₀ s)
  have shiftScale (k : ℕ) (c : ℝ) (S : Series) :
      seq (X^k*(C c*S)) n = c*lag k (seq S) n := by
    rw [seq_lag]; unfold lag; split <;> simp [seq_scale]
  have hD : seq (D K) = mass K := by funext i; exact coeff_mk _ _
  have hJ : seq (evenSeries (residual K s)) = evenSeq (residual K s) := by funext i; exact coeff_mk _ _
  simp only [seq_add,seq_sub,shiftScale] at h
  simp only [seq_lag] at h
  simpa only [seq_product,hD,hJ] using h

#print axioms frozen_coefficients

end
end ChenLin.MomentResolvent
