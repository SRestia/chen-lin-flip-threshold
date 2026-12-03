import GramRate

namespace ChenLin.GramCells
open ChenLin.DyadicBox ChenLin.GramInterval ChenLin.GramTraceTest ChenLin.GramRate
  ChenLin.FiniteMode ChenLin.FiniteHost ChenLin.SegmentLower ChenLin.PurePath ChenLin.ShortBlock
  ChenLin.GramMoments ChenLin.GramMomentDomain

structure Cube where
  q : I
  z : I
  w : I
deriving Repr, Inhabited, DecidableEq

def Cube.Has (c : Cube) (q z w : ℝ) := c.q.Has q ∧ c.z.Has z ∧ c.w.Has w
def betaI (C : Cube) := pointI (1/2)-C.q
def muI (C : Cube) := betaI C*C.z
def etaI (C : Cube) := muI C + (betaI C-muI C)*C.w
def ratioI (C : Cube) : I := ⟨(etaI C).lo,(betaI C).hi⟩
def vector (C : Cube) : ℕ → I
  | 0 => 1
  | 1 => muI C
  | 2 => muI C*etaI C
  | n+3 => vector C (n+2)*ratioI C

def test (high : Bool) (n : ℕ) (C : Cube) : Bool :=
  decide ((estimateI C.q (betaI C) (vector C) n).hi≤(polyI (baseI high C.q) (n+1)).lo)

def mid (x : I) := (x.lo+x.hi)/2
def left (x : I) : I := ⟨x.lo,mid x⟩
def right (x : I) : I := ⟨mid x,x.hi⟩

inductive Tree where
  | e
  | q : Tree → Tree → Tree
  | z : Tree → Tree → Tree
  | w : Tree → Tree → Tree
deriving Repr, Inhabited

def verify (high : Bool) (n : ℕ) : Tree → Cube → Bool
  | .e,c => test high n c
  | .q a b,c => verify high n a {c with q:=left c.q} && verify high n b {c with q:=right c.q}
  | .z a b,c => verify high n a {c with z:=left c.z} && verify high n b {c with z:=right c.z}
  | .w a b,c => verify high n a {c with w:=left c.w} && verify high n b {c with w:=right c.w}

theorem verify_q {hi n a b c}
    (ha : verify hi n a {c with q:=left c.q}=true)
    (hb : verify hi n b {c with q:=right c.q}=true) :
    verify hi n (.q a b) c=true := Bool.and_eq_true_iff.mpr ⟨ha,hb⟩
theorem verify_z {hi n a b c}
    (ha : verify hi n a {c with z:=left c.z}=true)
    (hb : verify hi n b {c with z:=right c.z}=true) :
    verify hi n (.z a b) c=true := Bool.and_eq_true_iff.mpr ⟨ha,hb⟩
theorem verify_w {hi n a b c}
    (ha : verify hi n a {c with w:=left c.w}=true)
    (hb : verify hi n b {c with w:=right c.w}=true) :
    verify hi n (.w a b) c=true := Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

private theorem beta_has {C : Cube} {q z w : ℝ} (hC : C.Has q z w) : (betaI C).Has (1/2-q) := by
  have h := sub_has (point_has (1/2)) hC.1
  convert h using 1 <;> norm_num [betaI]

private theorem vector_has {C : Cube} {q z w : ℝ} {M : ℕ → ℝ} (hC : C.Has q z w)
    (hz : z∈Set.Icc 0 1) (hw : w∈Set.Icc 0 1) (hb : 0≤1/2-q)
    (hp : ∀i,0≤M i)
    (hm :
      let β := 1/2-q
      let μ := β*z
      let η := μ+(β-μ)*w
      M 0=1 ∧ M 1=μ ∧ M 2=μ*η ∧ (∀k,η*M (k+1)≤M (k+2)) ∧ (∀ k,M (k+1)≤β*M k)) :
    ∀i,(vector C i).Has (M i) := by
  let b := 1/2-q
  let u := b*z
  let v := u+(b-u)*w
  have hB : (betaI C).Has b := beta_has hC
  have hU : (muI C).Has u := mul_has hB hC.2.1
  have hV : (etaI C).Has v := add_has hU (mul_has (sub_has hB hU) hC.2.2)
  have hu : u≤b := by dsimp [u,b]; nlinarith only [mul_nonneg hb (sub_nonneg.mpr hz.2)]
  have hv : v≤b := by dsimp [v]; nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hw.2)]
  intro n; induction n with
  | zero => rw [hm.1]; exact one_has
  | succ n ih =>
    cases n with
    | zero => rw [hm.2.1]; exact hU
    | succ n =>
      cases n with
      | zero => rw [hm.2.2.1]; exact mul_has hU hV
      | succ n =>
        have hlow : v*M (n+2)≤M (n+3) := hm.2.2.2.1 (n+1)
        have hhigh : M (n+3)≤b*M (n+2) := hm.2.2.2.2 (n+2)
        have hrange {r : ℝ} (hl : v≤r) (hh : r≤b) : (ratioI C).Has r :=
          ⟨hV.1.trans (mul_le_mul_of_nonneg_left hl Spos.le),
           (mul_le_mul_of_nonneg_left hh Spos.le).trans hB.2⟩
        by_cases h0 : M (n+2)=0
        · rw [h0,mul_zero] at hhigh
          have hn := le_antisymm hhigh (hp _)
          have he := mul_has ih (hrange (le_rfl : v≤v) hv)
          change (vector C (n+2)*ratioI C).Has (M (n+3))
          simpa only [hn,h0,zero_mul] using he
        · have hpos := lt_of_le_of_ne (hp _) (Ne.symm h0)
          let r := M (n+3)/M (n+2)
          have hr := hrange ((le_div_iff₀ hpos).2 hlow) ((div_le_iff₀ hpos).2 hhigh)
          have he := mul_has ih hr
          change (vector C (n+2)*ratioI C).Has (M (n+3))
          have eq : M (n+2)*(M (n+3)/M (n+2))=M (n+3) := by field_simp
          rwa [eq] at he

private theorem branch {X : I} {x : ℝ} (h : X.Has x) : (left X).Has x ∨ (right X).Has x := by
  rcases le_total (S*x) (mid X:ℝ) with hh|hh
  · exact Or.inl ⟨h.1,hh⟩
  · exact Or.inr ⟨hh,h.2⟩

theorem locate {high : Bool} {n : ℕ} (tree : Tree) {C : Cube}
    (hc : verify high n tree C=true) {q z w : ℝ} (hC : C.Has q z w) :
    ∃ D : Cube, D.Has q z w ∧ test high n D=true := by
  induction tree generalizing C with
  | e => exact ⟨C,hC,hc⟩
  | q a b ha hb =>
    have hab := Bool.and_eq_true_iff.mp hc
    rcases branch hC.1 with h|h
    · exact ha hab.1 ⟨h,hC.2⟩
    · exact hb hab.2 ⟨h,hC.2⟩
  | z a b ha hb =>
    have hab := Bool.and_eq_true_iff.mp hc
    rcases branch hC.2.1 with h|h
    · exact ha hab.1 ⟨hC.1,h,hC.2.2⟩
    · exact hb hab.2 ⟨hC.1,h,hC.2.2⟩
  | w a b ha hb =>
    have hab := Bool.and_eq_true_iff.mp hc
    rcases branch hC.2.2 with h|h
    · exact ha hab.1 ⟨hC.1,hC.2.1,h⟩
    · exact hb hab.2 ⟨hC.1,hC.2.1,h⟩

def root (a b : ℚ) : Cube := ⟨rational a b,⟨0,S⟩,⟨0,S⟩⟩
private theorem unit_has {z : ℝ} (hz : z∈Set.Icc 0 1) : (⟨0,S⟩:I).Has z := by
  refine ⟨by simpa only [Int.cast_zero] using mul_nonneg Spos.le hz.1,?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2 Spos.le

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem from_table {K : Kernel V} (hc : ∀i j,K i j+K j i=2)
    (hr : ∀i j,K i j∈Set.Icc 0 2) (hq : 0<degreeVariance K) (high : Bool)
    {a b : ℚ} (hqa : (a:ℝ)≤degreeVariance K) (hqb : degreeVariance K≤(b:ℝ))
    (hlo : high=false → degreeVariance K≤0.23) (n : ℕ) (ht : 4≤n+1)
    (tree : Tree) (hcheck : verify high n tree (root a b)=true) (u : V → ℝ) :
    energy (applyWord K (List.replicate (n+1) true) u) ≤
      target high (degreeVariance K)^(2*((n+1:ℕ)-ChenLin.ShortGram.P))*energy u := by
  let q := degreeVariance K
  let b₀ := 1/2-q
  have hq1 : q≤1/3 := degreeVariance_le_third hr hc
  have hb : 0≤b₀ := by dsimp [b₀]; linarith
  have hB : CenteredBound K b₀ := fun v _ => ChenLin.CenteredEnergy.image_variance_bound hc hr v
  obtain ⟨z,hz,w,hw,h⟩ := moment_domain hc hq hB
  have hroot : (root a b).Has q z w := ⟨rational_has ⟨hqa,hqb⟩,unit_has hz,unit_has hw⟩
  obtain ⟨D,hD,htrue⟩ := locate tree hcheck hroot
  have hM := vector_has hD hz hw hb (moment_nonneg hq)
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  have htrace := trace_estimate hc hr hq hb hB n u
  have he := estimate_has hD.1 (beta_has hD) hM n
  have hu := le_of_hi_lo he (poly_has (base_has high hD.1) (n+1)) (of_decide_eq_true htrue)
  exact htrace.trans (mul_le_mul_of_nonneg_right
    (hu.trans (target_bound high ⟨hq.le,hq1⟩ hlo (n+1) ht)) (energy_nonneg u))

#print axioms from_table
end
end ChenLin.GramCells




