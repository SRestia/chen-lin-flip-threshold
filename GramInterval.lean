import DyadicBox
import GramMomentDomain

/-! Fixed-point interpretation of the signed-word, Gram, and Frobenius
recurrences. All computations are over integers, and every bound transfers to
the corresponding real quantity for every host represented by the input. -/
namespace ChenLin.GramInterval
open ChenLin.DyadicBox ChenLin.GramMoments ChenLin.GramCompression

def negPow (k : ℕ) (v : I) : I := if k%2=0 then v else -v
def momentI (M : ℕ → I) (k : ℕ) : I := if k%2=0 then negPow (k/2) (M (k/2)) else 0

def sumI (F : ℕ → I) : ℕ → I | 0 => 0 | n+1 => sumI F n+F n

def seriesI (v : ℕ → I) : ℕ → List I → I
  | _,[] => 0
  | j,c::p => c*v j+seriesI v (j+1) p

def signI (b : Bool) : I := if b then 1 else -1

def fieldsI (q : I) (M : ℕ → I) : List Bool → I × List I
  | [] => (0,[])
  | b::w =>
    let (l,p) := fieldsI q M w
    let s := signI b
    (l+s*seriesI (momentI M) 0 p, s*(1-q*l)::p.map (s*·))

def gramI (M : ℕ → I) (p r : List I) : I :=
  seriesI (fun i => seriesI (fun j => negPow i (momentI M (i+j))) 0 r) 0 p

def corrI (M : ℕ → I) (rows : ℕ → List I) (n : ℕ) := sumI (fun i => sumI (fun j =>
  negPow j (momentI M (j+i)) * gramI M (rows (n-j)) (rows (n-i))) (n+1)) (n+1)
def traceI (M : ℕ → I) (rows : ℕ → List I) (n : ℕ) :=
  sumI (fun i => seriesI (fun j=>negPow i (momentI M (i+j))) (n+1) (rows (n-i))) (n+1)

theorem negPow_has {A : I} {a : ℝ} (h : A.Has a) (k : ℕ) :
    (negPow k A).Has ((-1:ℝ)^k*a) := by
  obtain ⟨j,hj|hj⟩ := Nat.even_or_odd' k <;> subst k
  · simpa [negPow,pow_mul] using h
  · simpa [negPow,show (2*j+1)%2=1 by omega,pow_succ,pow_mul] using neg_has h

theorem moment_has {M : ℕ → I} {μ : ℕ → ℝ} (h : ∀i,(M i).Has (μ i)) (k : ℕ) :
    (momentI M k).Has (signedMoment μ k) := by
  unfold momentI signedMoment
  split
  · exact negPow_has (h _) _
  · exact zero_has

theorem sum_has {F : ℕ → I} {f : ℕ → ℝ} (h : ∀i,(F i).Has (f i)) (n : ℕ) :
    (sumI F n).Has (∑ i ∈ Finset.range n,f i) := by
  induction n with
  | zero => simpa [sumI] using zero_has
  | succ n ih => rw [sumI,Finset.sum_range_succ]; exact add_has ih (h _)

abbrev Rel := List.Forall₂ I.Has

theorem series_has {F : ℕ → I} {f : ℕ → ℝ} (hf : ∀i,(F i).Has (f i))
    {P : List I} {p : List ℝ} (hp : Rel P p) (n : ℕ) :
    (seriesI F n P).Has (series f n p) := by
  induction hp generalizing n with
  | nil => exact zero_has
  | cons hc _ ih => exact add_has (mul_has hc (hf _)) (ih _)

private theorem scale_list {S : I} {s : ℝ} (hs : S.Has s)
    {P : List I} {p : List ℝ} (hp : Rel P p) : Rel (P.map (S*·)) (p.map (s*·)) := by
  induction hp with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (mul_has hs hc) ih

theorem fields_has {Q : I} {q : ℝ} (hQ : Q.Has q) {M : ℕ → I} {μ : ℕ → ℝ}
    (hM : ∀i,(M i).Has (μ i)) (w : List Bool) :
    ((fieldsI Q M w).1).Has (runFields q μ w).1 ∧ Rel (fieldsI Q M w).2 (runFields q μ w).2 := by
  induction w with
  | nil => exact ⟨zero_has,.nil⟩
  | cons b w ih =>
    have hs : (signI b).Has (ChenLin.FiniteMode.sign b) := by
      cases b
      · exact neg_has one_has
      · exact one_has
    exact ⟨add_has ih.1 (mul_has hs (series_has (moment_has hM) ih.2 0)),
      .cons (mul_has hs (sub_has one_has (mul_has hQ ih.1))) (scale_list hs ih.2)⟩

theorem gram_has {M : ℕ → I} {μ : ℕ → ℝ} (hM : ∀i,(M i).Has (μ i))
    {P R : List I} {p r : List ℝ} (hp : Rel P p) (hr : Rel R r) :
    (gramI M P R).Has (gram μ p r) :=
  series_has (fun i => series_has (fun j => negPow_has (moment_has hM (i+j)) i) hr 0) hp 0

theorem corr_has {M : ℕ → I} {μ : ℕ → ℝ} (hM : ∀i,(M i).Has (μ i))
    {q : ℝ} {rows : ℕ → List I} (hr : ∀k,Rel (rows k) (rowCoeffs q μ k)) (n : ℕ) :
    (corrI M rows n).Has (corrGram q μ n) :=
  sum_has (fun i=>sum_has (fun j=>mul_has (negPow_has (moment_has hM (j+i)) j)
    (gram_has hM (hr _) (hr _))) _) _

theorem trace_has {M : ℕ → I} {μ : ℕ → ℝ} (hM : ∀i,(M i).Has (μ i))
    {q : ℝ} {rows : ℕ → List I} (hr : ∀k,Rel (rows k) (rowCoeffs q μ k)) (n : ℕ) :
    (traceI M rows n).Has (mixedTrace q μ n) :=
  sum_has (fun i=>series_has (fun j=>negPow_has (moment_has hM (i+j)) i) (hr _) _) _

#print axioms corr_has
#print axioms trace_has
end ChenLin.GramInterval

