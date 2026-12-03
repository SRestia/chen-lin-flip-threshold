import ShortBlockFinite

/-! Scalar moment evaluation of arbitrary oriented path profiles. This is the
mathematical interpretation of the loss/coefficient-list recurrence in the
finite Gram verifier. Coefficients are in ascending powers of the skew block. -/

namespace ChenLin.GramMoments
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath ChenLin.ShortBlock
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Dot product of a coefficient list with a shifted scalar sequence. -/
def series (v : ℕ → ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | j, c::p => c*v j + series v (j+1) p

def signedMoment (μ : ℕ → ℝ) (r : ℕ) : ℝ := if r%2=0 then (-1)^ (r/2)*μ (r/2) else 0

def moments (K : Kernel V) (r : ℕ) : ℝ :=
  energy (powerVector (block K) (bias K) r) / degreeVariance K

def vec (K : Kernel V) := powerVector (block K) (bias K)

def evalFrom (K : Kernel V) : ℕ → List ℝ → V → ℝ
  | _, [], _ => 0
  | i, c::p, x => c*vec K i x + evalFrom K (i+1) p x

def gram (μ : ℕ → ℝ) (p r : List ℝ) : ℝ :=
  series (fun i => series (fun j => (-1)^i*signedMoment μ (i+j)) 0 r) 0 p

/-- Apply the rightmost edge first. The true sign is +1. -/
def runFields (q : ℝ) (μ : ℕ → ℝ) : List Bool → ℝ × List ℝ
  | [] => (0,[])
  | b::w =>
    let (loss,p) := runFields q μ w
    let s := sign b
    (loss+s*series (signedMoment μ) 0 p, s*(1-q*loss)::p.map (s*·))

theorem basic_moment {K : Kernel V} (hc : ∀i j, K i j+K j i=2)
    (hq : 0<degreeVariance K) (r : ℕ) :
    pair (bias K) (vec K r) = degreeVariance K * signedMoment (moments K) r := by
  unfold vec
  obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' r <;> subst r
  · rw [(power_pair_parity hc (bias K) n).1]
    simp [signedMoment,moments,energy, show (2*n)/2=n by omega]
    field_simp
  · rw [(power_pair_parity hc (bias K) n).2]
    simp [signedMoment, show (2*n+1)%2=1 by omega]

/-- A scalar entry in the Gram matrix of the Krylov vectors. -/
theorem shifted_moment {K : Kernel V} (hc : ∀i j, K i j+K j i=2)
    (hq : 0<degreeVariance K) (i j : ℕ) :
    pair (vec K i) (vec K j) = degreeVariance K * ((-1)^i*signedMoment (moments K) (i+j)) := by
  induction i generalizing j with
  | zero => simpa only [vec,powerVector,Nat.zero_add,pow_zero,one_mul] using basic_moment hc hq j
  | succ i ih =>
    have hh := PurePath.block_adjoint hc (vec K i) (vec K j)
    change pair (vec K i) (vec K (j+1)) = -pair (vec K (i+1)) (vec K j) at hh
    rw [ih,show i+(j+1)=i+1+j by omega] at hh
    rw [pow_succ]; linarith only [hh]

omit [Nonempty V] in
private theorem linear_apply (B : Kernel V) (c : ℝ) (u v : V → ℝ) :
    applyK B (fun j => c*u j + v j) = fun i => c*applyK B u i + applyK B v i := by
  funext i
  simp [applyK,mul_add,mul_left_comm (B i _) c]

omit [Nonempty V] in
theorem apply_eval (K : Kernel V) (p : List ℝ) (i : ℕ) :
    applyK (block K) (evalFrom K i p) = evalFrom K (i+1) p := by
  induction p generalizing i with
  | nil => funext x; simp [evalFrom,applyK,avg]
  | cons c p ih =>
    change applyK (block K) (fun x => c*vec K i x + evalFrom K (i+1) p x) = _
    rw [linear_apply,ih]; rfl

omit [Fintype V] [Nonempty V] in
theorem series_scale (f : ℕ → ℝ) (t : ℝ) (p : List ℝ) (i : ℕ) :
    series (fun j => t*f j) i p = t*series f i p := by
  induction p generalizing i with
  | nil => simp [series]
  | cons a p ih => simp only [series,ih]; ring

omit [Nonempty V] in
theorem eval_scale (K : Kernel V) (s : ℝ) (p : List ℝ) (i : ℕ) (x : V) :
    evalFrom K i (p.map (s*·)) x = s*evalFrom K i p x := by
  induction p generalizing i with
  | nil => simp [evalFrom]
  | cons a p ih => simp only [List.map_cons,evalFrom,ih]; ring

theorem eval_mean_zero {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (p : List ℝ) (i : ℕ) : avg (evalFrom K i p) = 0 := by
  have hv (j : ℕ) : avg (vec K j) = 0 := by
    cases j with
    | zero => exact bias_mean hc
    | succ j => exact block_mean hc _
  induction p generalizing i with
  | nil => exact avg_const _
  | cons a p ih =>
    change avg (fun x => a*vec K i x + evalFrom K (i+1) p x) = 0
    simp [hv,ih]

omit [Nonempty V] in
private theorem linear_pair (u v w : V → ℝ) (c : ℝ) :
    pair (fun x => c*u x+v x) w = c*pair u w+pair v w := by
  simp [pair,add_mul,mul_assoc]

omit [Nonempty V] in
private theorem right_pair (u v w : V → ℝ) (c : ℝ) :
    pair w (fun x => c*u x+v x) = c*pair w u+pair w v := by
  simp only [pair,mul_add,mul_left_comm (w _) c,avg_add,avg_scale]

omit [Nonempty V] in
theorem eval_pair_left (K : Kernel V) (v : V → ℝ) (p : List ℝ) (i : ℕ) :
    pair (evalFrom K i p) v = series (fun j => pair (vec K j) v) i p := by
  induction p generalizing i with
  | nil => simp [evalFrom,pair,series,avg]
  | cons c p ih =>
    change pair (fun x => c*vec K i x + evalFrom K (i+1) p x) v = _
    rw [linear_pair,ih]; rfl

omit [Nonempty V] in
theorem eval_pair_right (K : Kernel V) (v : V → ℝ) (p : List ℝ) (i : ℕ) :
    pair v (evalFrom K i p) = series (fun j => pair v (vec K j)) i p := by
  induction p generalizing i with
  | nil => simp [evalFrom,pair,series,avg]
  | cons c p ih =>
    change pair v (fun x => c*vec K i x + evalFrom K (i+1) p x) = _
    rw [right_pair,ih]; rfl

theorem eval_pair {K : Kernel V} (hc : ∀i j, K i j+K j i=2) (hq : 0<degreeVariance K)
    (p r : List ℝ) :
    pair (evalFrom K 0 p) (evalFrom K 0 r) = degreeVariance K * gram (moments K) p r := by
  rw [eval_pair_left]
  simp_rw [eval_pair_right,shifted_moment hc hq,series_scale]
  unfold gram
  simp_rw [series_scale]

theorem signed_step {K : Kernel V} (hc : ∀i j, K i j+K j i=2)
    (b : Bool) (v : V → ℝ) (hv : avg v=0) (a : ℝ) (i : V) :
    applyK (step K b) (fun j => a+v j) i =
      (a-sign b*pair (bias K) v) + sign b*(a*bias K i+applyK (block K) v i) := by
  cases b
  · have hh (j : V) : step K false i j * (a+v j) = 2*a+2*v j-K i j*(a+v j) := by
      change K j i*(a+v j) = _
      rw [show K j i = 2-K i j by linarith [hc i j]]; ring
    unfold applyK
    simp_rw [hh,avg_sub,avg_add,avg_const,avg_scale,hv]
    change _ - applyK K (fun j => a+v j) i = _
    rw [step_formula _ hv]
    simp [sign,applyK]; ring
  · change applyK K (fun j => a+v j) i = _
    simpa [sign] using step_formula (K:=K) v hv a i

/-- For every Boolean word, the loss and coefficient list describe the genuine
rooted transfer on this finite kernel. The Python fields have the same order
when edges are applied from right to left. -/
theorem fields_profile {K : Kernel V} (hc : ∀i j, K i j+K j i=2) (hq : 0<degreeVariance K)
    (w : List Bool) (i : V) :
    let (loss,p) := runFields (degreeVariance K) (moments K) w
    rooted K w i = (1-degreeVariance K*loss) + evalFrom K 0 p i := by
  induction w generalizing i with
  | nil => simp [rooted,runFields,evalFrom]
  | cons b w ih =>
    let q := degreeVariance K
    let p := (runFields q (moments K) w).2
    let l := (runFields q (moments K) w).1
    let α := 1-q*l
    have hroot : rooted K w = fun j => α+evalFrom K 0 p j := funext ih
    have hm : pair (bias K) (evalFrom K 0 p) = q*series (signedMoment (moments K)) 0 p := by
      rw [eval_pair_right]; simp_rw [basic_moment hc hq,series_scale]; rfl
    change applyK (step K b) (rooted K w) i = _
    rw [hroot,signed_step hc b _ (eval_mean_zero hc p 0)]
    change _ = 1-q*(l+sign b*series (signedMoment (moments K)) 0 p) +
      evalFrom K 0 (sign b*α :: p.map (sign b*·)) i
    rw [evalFrom,eval_scale,hm,apply_eval]
    change _ = _ + (sign b*α*bias K i + _)
    dsimp only [α]
    ring

theorem fields_mean {K : Kernel V} (hc : ∀i j, K i j+K j i=2) (hq : 0<degreeVariance K)
    (w : List Bool) :
    density K w = 1 - degreeVariance K*(runFields (degreeVariance K) (moments K) w).1 := by
  change avg (fun i => rooted K w i) = _
  simp_rw [fields_profile hc hq w]
  rw [avg_add,avg_const,eval_mean_zero hc,add_zero]

/-- The centered part of any rooted signed word has the energy used in the
Gram verifier. Applying it to a word concatenated with its adjoint gives
the squared norm of the mixed Gram column. -/
theorem fields_energy {K : Kernel V} (hc : ∀i j, K i j+K j i=2) (hq : 0<degreeVariance K)
    (w : List Bool) :
    let p := (runFields (degreeVariance K) (moments K) w).2
    energy (fun i => rooted K w i-density K w) = degreeVariance K*gram (moments K) p p := by
  dsimp only
  simp_rw [fields_profile hc hq w,fields_mean hc hq,add_sub_cancel_left]
  exact eval_pair hc hq _ _

#print axioms fields_profile
#print axioms fields_energy
end
end ChenLin.GramMoments


