import GramInterval

/-! A one-row test using the norm of the constant column and an upper bound
for the restriction to its orthogonal complement. It bypasses the mixed Gram
column for the finite lengths above three. -/

namespace ChenLin.GramTraceTest
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramMoments ChenLin.GramSchur ChenLin.GramCompression
  ChenLin.GramInterval ChenLin.DyadicBox
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem column_sum_bound (K : Kernel V) (w : List Bool) (D : ℝ) (hD : 0≤D)
    (hT : ∀v,avg v=0 → energy (applyWord K w v)≤D*energy v) (f : V → ℝ) :
    energy (applyWord K w f)≤(density K (adj w++w)+D)*energy f := by
  let m := avg f
  let v := center f
  let z := rooted K w
  have hv : avg v=0 := center_mean f
  have split : f = fun i=>m*(1:ℝ)+v i := by simpa [m,v] using reassemble f
  have hsum : applyWord K w f = fun i=>m*z i+applyWord K w v i := by
    conv_lhs => rw [split,word_linear,apply_one]
  have hrestSq : rms (applyWord K w v)^2≤(Real.sqrt D*rms v)^2 := by
    rw [mul_pow,rms_sq,rms_sq,Real.sq_sqrt hD]; exact hT v hv
  have hrest := le_of_sq_le_sq hrestSq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hnorm := rms_linear m z (applyWord K w v)
  have htotal : rms (applyWord K w f)≤|m| * rms z+Real.sqrt D*rms v := by
    rw [hsum]; exact hnorm.trans (add_le_add_right hrest _)
  have hs : rms (applyWord K w f)^2 ≤ (|m| * rms z+Real.sqrt D*rms v)^2 :=
    pow_le_pow_left₀ (by exact Real.sqrt_nonneg _ : 0≤rms (applyWord K w f)) htotal 2
  have hcs : (|m| * rms z+Real.sqrt D*rms v)^2 ≤
      (rms z^2+(Real.sqrt D)^2)*(m^2+rms v^2) := by
    nlinarith only [sq_nonneg (|m| * Real.sqrt D-rms z*rms v),sq_abs m,
      congrArg (fun x:ℝ=>x*(rms z)^2) (sq_abs m),
      congrArg (fun x:ℝ=>x*(Real.sqrt D)^2) (sq_abs m)]
  rw [rms_sq] at hs
  have htotal' := hs.trans hcs
  rw [rms_sq,rms_sq,Real.sq_sqrt hD] at htotal'
  rw [split_energy f]
  exact (by simpa only [z,energy_one_output] using htotal')

/-- The genuine squared operator norm is bounded by a real polynomial of
the path moments and one centered spectral bound. -/
theorem trace_estimate {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j∈Set.Icc 0 2) (hq : 0<degreeVariance K)
    {β : ℝ} (hb : 0≤β) (hB : CenteredBound K β) (n : ℕ) (u : V → ℝ) :
    let q := degreeVariance K
    let M := moments K
    let fwd := List.replicate (n+1) true
    let back := List.replicate (n+1) false
    let p := (runFields q M back).2
    let (l,pf) := runFields q M fwd
    energy (applyWord K fwd u) ≤
      ((1-q*l)^2+q*gram M pf pf+q*gram M p p+
        (β^n*(1-2*q)+2*q*mixedTrace q M n+q^2*corrGram q M n))*energy u := by
  let q := degreeVariance K
  let M := moments K
  let fwd := List.replicate (n+1) true
  let back := List.replicate (n+1) false
  let d := β^n*(1-2*q)+2*q*mixedTrace q M n+q^2*corrGram q M n
  have hD := compression_bound K fwd d (fun v hv => compression_hs_bound hc hr hq hb hB n v hv)
  let D := d+energy (center (rooted K (adj fwd)))
  have hD0 : 0≤D := by
    have h := hD (bias K) (bias_mean hc)
    rw [bias_energy] at h
    change energy _ ≤ D*degreeVariance K at h
    exact nonneg_of_mul_nonneg_left ((energy_nonneg _).trans h) hq
  have h := column_sum_bound K fwd D hD0 hD u
  have hback : adj fwd=back := by simp [adj,fwd,back]
  have hE : energy (center (rooted K back)) = q*gram M (runFields q M back).2 (runFields q M back).2 :=
    fields_energy hc hq back
  have hf : density K (back++fwd) =
      (1-q*(runFields q M fwd).1)^2+
        q*gram M (runFields q M fwd).2 (runFields q M fwd).2 := by
    rw [← hback,← energy_one_output,split_energy]
    change (density K fwd)^2+energy (fun i=>rooted K fwd i-density K fwd)=_
    rw [fields_energy hc hq,fields_mean hc hq]
  dsimp only [D] at h
  rw [hback,hE,hf] at h
  dsimp only
  change energy (applyWord K fwd u) ≤ ((1-q*_)^2+q*_+q*_+d)*energy u
  apply h.trans_eq
  dsimp only [q,M]; ring

end

def estimateI (Q B : I) (M : ℕ → I) (n : ℕ) : I :=
  let front := List.replicate (n+1) true
  let rows := fun k => (fieldsI Q M (List.replicate k false)).2
  let p := rows (n+1)
  let (l,pf) := fieldsI Q M front
  square (1-Q*l)+Q*gramI M pf pf+Q*gramI M p p +
    (B^n*(1-2*Q)+2*Q*traceI M rows n+square Q*corrI M rows n)

theorem estimate_has {Q B : I} {M : ℕ→I} {q β : ℝ} {μ : ℕ→ℝ}
    (hQ : Q.Has q) (hB : B.Has β) (hM : ∀i,(M i).Has (μ i)) (n : ℕ) :
    let back := List.replicate (n+1) false
    let front := List.replicate (n+1) true
    let p := (runFields q μ back).2
    let (l,pf) := runFields q μ front
    (estimateI Q B M n).Has
      ((1-q*l)^2+q*gram μ pf pf+q*gram μ p p+
        (β^n*(1-2*q)+2*q*mixedTrace q μ n+q^2*corrGram q μ n)) := by
  let rows := fun k => (fieldsI Q M (List.replicate k false)).2
  have hr (k : ℕ) : Rel (rows k) (rowCoeffs q μ k) := (fields_has hQ hM _).2
  have htwo : (2:I).Has 2 := by change (integer 2).Has 2; simpa only [Int.cast_ofNat] using integer_has 2
  have hfront := fields_has hQ hM (List.replicate (n+1) true)
  exact add_has (add_has (add_has (square_has (sub_has one_has (mul_has hQ hfront.1)))
    (mul_has hQ (gram_has hM hfront.2 hfront.2))) (mul_has hQ (gram_has hM (hr _) (hr _))))
    (add_has (add_has (mul_has (pow_has hB n) (sub_has one_has (mul_has htwo hQ)))
      (mul_has (mul_has htwo hQ) (trace_has hM hr n))) (mul_has (square_has hQ) (corr_has hM hr n)))

#print axioms trace_estimate
#print axioms estimate_has
end ChenLin.GramTraceTest



