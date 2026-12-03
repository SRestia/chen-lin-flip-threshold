import GramMoments

/-! The finite Gram test, for arbitrary path words, in the original uniform
inner product. The sole operator hypothesis is a bound on the compression to
the orthogonal complement of the constant vector. -/

namespace ChenLin.GramSchur
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

def adj (w : List Bool) := w.reverse.map Bool.not
def center (f : V → ℝ) (i : V) := f i-avg f

theorem center_mean (f : V → ℝ) : avg (center f)=0 := by
  change avg (fun i => f i-avg f)=0
  rw [avg_sub,avg_const,sub_self]

omit [Nonempty V] in
theorem reassemble (f : V → ℝ) : f = fun i => avg f+center f i := by funext i; simp [center]

theorem split_energy (f : V → ℝ) : energy f = (avg f)^2 + energy (center f) := by
  conv_lhs => rw [reassemble f]
  exact energy_const_add _ _ (center_mean f)

omit [Nonempty V] in
theorem center_pair (u v : V → ℝ) (hv : avg v=0) : pair (center u) v = pair u v := by
  simp [center,pair,sub_mul,avg_sub,avg_scale,hv]

omit [Nonempty V] in
theorem word_linear (K : Kernel V) (w : List Bool) (s : ℝ) (v u : V → ℝ) :
    applyWord K w (fun x => s*v x+u x) = fun x => s*(applyWord K w v x)+applyWord K w u x := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change applyK (step K b) (applyWord K w _) = _
    rw [ih,ksplit]; rfl

omit [Nonempty V] in
private theorem flip_apply (K : Kernel V) (b : Bool) (u v : V → ℝ) :
    pair u (applyK (step K b) v) = pair (applyK (step K (!b)) u) v := by
  let F := fun i j => u i * (step K b i j*v j)
  have hleft : pair u (applyK (step K b) v) = avg (fun i => avg (F i)) := by
    simp [pair,applyK,F]
  have hr (j : V) : avg (fun i => F i j) = applyK (step K (!b)) u j * v j := by
    have he (i : V) : F i j = step K (!b) j i*u i * v j := by
      dsimp only [F]; cases b <;> simp [step] <;> ring
    simp only [he,avg_right,applyK]
  rw [hleft,average_swap F]; simp_rw [hr]; rfl

omit [Nonempty V] in
theorem word_adjoint (K : Kernel V) (w : List Bool) (u v : V → ℝ) :
    pair u (applyWord K w v) = pair (applyWord K (adj w) u) v := by
  induction w generalizing u with
  | nil => rfl
  | cons b w ih =>
    change pair u (applyK (step K b) (applyWord K w v)) = _
    rw [flip_apply,ih]
    simp [adj,List.reverse_cons,apply_append,applyWord]; rfl

omit [Nonempty V] in
theorem one_pair (u : V → ℝ) : pair (fun _ => 1) u=avg u := by simp [pair]

omit [Nonempty V] in
theorem energy_one_output (K : Kernel V) (w : List Bool) :
    energy (rooted K w) = density K (adj w++w) := by
  change pair (rooted K w) (rooted K w) = avg (rooted K (adj w++w))
  conv_rhs => rw [← apply_one,apply_append,apply_one,← one_pair,word_adjoint]
  simp [adj,List.map_reverse,List.map_map,Function.comp_def,apply_one]

omit [Nonempty V] in
theorem mixed_output (K : Kernel V) (w : List Bool) (v : V → ℝ) (hv : avg v=0) :
    pair (rooted K w) (applyWord K w v) = pair (center (rooted K (adj w++w))) v := by
  rw [center_pair _ _ hv,word_adjoint]
  conv_rhs => rw [← apply_one,apply_append,apply_one]

omit [Nonempty V] in
theorem mean_output (K : Kernel V) (w : List Bool) (v : V → ℝ) (hv : avg v=0) :
    avg (applyWord K w v) = pair (center (rooted K (adj w))) v := by
  rw [center_pair _ _ hv,← one_pair,word_adjoint,apply_one]

theorem compression_bound (K : Kernel V) (w : List Bool) (d : ℝ)
    (hd : ∀ v, avg v=0 → energy (center (applyWord K w v)) ≤ d*energy v)
    (v : V → ℝ) (hv : avg v=0) :
    energy (applyWord K w v) ≤ (d+energy (center (rooted K (adj w))))*energy v := by
  rw [split_energy (applyWord _ _ _),mean_output K w v hv]
  linarith only [cauchy_sq (center (rooted K (adj w))) v,hd v hv]

/-- Schur's determinant criterion is sufficient including a zero pivot. -/
private theorem schur_semidefinite {A B D U : ℝ} (hA : A ≤ U) (hD : D ≤ U)
    (hdet : B^2 ≤ (U-A)*(U-D)) (x y : ℝ) :
    A*x^2+2*B*x*y+D*y^2 ≤ U*(x^2+y^2) := by
  obtain he|hl := eq_or_lt_of_le hA
  · subst A
    have hB : B=0 := by nlinarith [sq_nonneg B]
    rw [hB]; nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg y)]
  · exact ChenLin.ShortGram.schur hl hdet x y

/-- A scalar certificate for the mean, the mixed Gram entry and the centered
compression implies the full all-input norm bound. -/
theorem word_schur (K : Kernel V) (w : List Bool) (d U : ℝ)
    (hd : ∀ v, avg v=0 → energy (center (applyWord K w v)) ≤ d*energy v)
    (hA : density K (adj w++w) ≤ U)
    (hD : d+energy (center (rooted K (adj w))) ≤ U)
    (hdet : energy (center (rooted K (adj w++w))) ≤
      (U-density K (adj w++w))*(U-(d+energy (center (rooted K (adj w)))))) (f : V → ℝ) :
    energy (applyWord K w f) ≤ U*energy f := by
  let m := avg f
  let v := center f
  let B := rms (center (rooted K (adj w++w)))
  have hv : avg v=0 := center_mean f
  have hs : f = fun i => m*(1:ℝ)+v i := by simpa [m,v] using reassemble f
  have hout : applyWord K w f = fun i => m*rooted K w i+applyWord K w v i := by
    conv_lhs => rw [hs,word_linear,apply_one]
  have he := expand_energy m 1 (rooted K w) (applyWord K w v)
  simp only [one_mul,one_pow,energy_one_output,mixed_output K w v hv] at he
  have hcross : m*pair (center (rooted K (adj w++w))) v ≤ |m| * (B*rms v) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_pair_le _ _) (abs_nonneg _))
  have hh := schur_semidefinite (B:=B) hA hD ((rms_sq _).le.trans hdet) |m| (rms v)
  rw [sq_abs,rms_sq] at hh
  have hrest := compression_bound K w d hd v hv
  rw [hout,he,split_energy f]
  change _ ≤ U*(m^2 + energy v)
  linarith only [hcross,hrest,hh]

/-- Exact variables tested by the finite moment program. The normalized
quantity hL gives the pivot-to-variance ratio. -/
theorem word_schur_of_fields {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hq : 0<degreeVariance K) (w : List Bool) (d U hL : ℝ)
    (hd : ∀ v, avg v=0 → energy (center (applyWord K w v)) ≤ d*energy v)
    (hU : U=1+degreeVariance K*hL)
    (hcert :
      let q := degreeVariance K
      let μ := moments K
      let (l,p) := runFields q μ (adj w++w)
      let v := gram μ (runFields q μ (adj w)).2 (runFields q μ (adj w)).2
      d+q*v≤U ∧ 0≤hL+l ∧ gram μ p p≤(hL+l)*(U-(d+q*v))) (f : V → ℝ) :
    energy (applyWord K w f) ≤ U*energy f := by
  dsimp only at hcert
  apply word_schur K w d U hd
  · rw [fields_mean hc hq]
    linarith only [hU,mul_nonneg hq.le hcert.2.1]
  · change d+energy (fun i => rooted K (adj w) i-density K (adj w)) ≤ U
    rw [fields_energy hc hq]; exact hcert.1
  · change energy (fun i => rooted K (adj w++w) i-density K (adj w++w)) ≤
      (U-density K (adj w++w))*(U-(d+energy (fun i => rooted K (adj w) i-density K (adj w))))
    rw [fields_energy hc hq,fields_energy hc hq,fields_mean hc hq]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcert.2.2 hq.le
      _ = _ := by rw [hU]; ring

#print axioms word_schur_of_fields
end
end ChenLin.GramSchur


