import Mathlib
import ShortBlockFinite
import MassRatios

/-! Two real scalar channels of a polynomial in a finite-dimensional skew operator. -/
namespace ChenLin.SpectralChannels

open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficients are listed in ascending order of the power. -/
def run (B : E →ₗ[ℝ] E) : List ℝ → E →ₗ[ℝ] E
  | [] => 0
  | a::l => a • LinearMap.id + B.comp (run B l)

/-- Real coefficient and coefficient of the first skew power, on a plane with B² = -y. -/
def channels (y : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0,0)
  | a::l => (a-y*(channels y l).2, (channels y l).1)

private theorem run_commute (B : E →ₗ[ℝ] E) (l : List ℝ) (x : E) :
    run B l (B x) = B (run B l x) := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_smul,ih]

private theorem run_adjoint (B : E →ₗ[ℝ] E)
    (hs : ∀ x y, ⟪B x,y⟫ = -⟪x,B y⟫) (l : List ℝ) (x z : E) :
    ⟪run B l x,z⟫ = ⟪x,run (-B) l z⟫ := by
  induction l generalizing z with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run, LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [hs,ih]
    have hc := run_commute (-B) l z
    simp only [LinearMap.neg_apply, map_neg,neg_inj] at hc
    simp [hc]

private theorem plane (B : E →ₗ[ℝ] E) (y : ℝ) (e : E) (he : B (B e) = (-y) • e)
    (l : List ℝ) : run B l e = (channels y l).1 • e + (channels y l).2 • B e := by
  induction l with
  | nil => simp [run,channels]
  | cons a l ih =>
    simp only [run,channels,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,ih,map_add,map_smul,he]
    module

private theorem gram_plane (B : E →ₗ[ℝ] E) (y : ℝ) (e : E) (he : B (B e) = (-y) • e)
    (l : List ℝ) : run (-B) l (run B l e) =
      ((channels y l).1^2 + y*(channels y l).2^2) • e := by
  have hn : (-B) ((-B) e) = (-y) • e := by simp [he]
  have hc := run_commute (-B) l e
  simp only [LinearMap.neg_apply,map_neg,neg_inj] at hc
  rw [plane B y e he l,map_add,map_smul,map_smul,hc,plane (-B) y e hn l]
  simp only [LinearMap.neg_apply,map_add,map_smul,map_neg,he]
  module

variable [FiniteDimensional ℝ E]

/-- The same nonnegative spectral masses and nodes work for every polynomial.
The measure has mass `‖d‖²` and is supported on the interval proved for `-B²`. -/
theorem finite_spectral_channels (B : E →ₗ[ℝ] E) (d : E) (β : ℝ)
    (hs : ∀ x y, ⟪B x,y⟫ = -⟪x,B y⟫) (hn : ∀ x, ‖B x‖^2 ≤ β * ‖x‖^2) :
    ∃ (y w : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ β ∧ 0 ≤ w i) ∧ (∑ i, w i) = ‖d‖^2 ∧
      ∀ l, ‖run B l d‖^2 = ∑ i, w i*((channels (y i) l).1^2+y i*(channels (y i) l).2^2) := by
  classical
  let T := -(B.comp B)
  have hT : T.IsSymmetric := by
    intro x z
    change ⟪-(B (B x)),z⟫ = ⟪x,-(B (B z))⟫
    simp [hs]
  let b := hT.eigenvectorBasis rfl
  let y := hT.eigenvalues rfl
  have he (i) : B (B (b i)) = -y i • b i := by
    have e := hT.apply_eigenvectorBasis rfl i
    change -B (B (b i)) = y i • b i at e
    simpa using congrArg Neg.neg e
  have hy (i) : ‖B (b i)‖^2 = y i := by
    have h := hs (b i) (B (b i))
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one] at h
    linarith
  use y, fun i => ⟪b i,d⟫^2
  refine ⟨fun i => ⟨(hy i).symm ▸ sq_nonneg _, ?_,sq_nonneg _⟩, ?_, ?_⟩
  · simpa [hy,b.orthonormal.norm_eq_one] using hn (b i)
  · have h := b.sum_inner_mul_inner d d
    simpa only [real_inner_comm d,← sq,real_inner_self_eq_norm_sq] using h
  · intro l
    let G := (run (-B) l).comp (run B l)
    have eig (i) : G (b i) = ((channels (y i) l).1^2+y i*(channels (y i) l).2^2) • b i :=
      gram_plane B (y i) (b i) (he i) l
    calc
      ‖run B l d‖^2 = ⟪d,G d⟫ := by
        rw [← real_inner_self_eq_norm_sq,run_adjoint B hs]; rfl
      _ = _ := by
        conv_lhs => rw (occs := [2]) [← b.sum_repr' d]
        simp only [map_sum,map_smul,eig,inner_sum,real_inner_smul_right,real_inner_comm d]
        apply sum_congr rfl; intro i _
        ring

#print axioms finite_spectral_channels
/-- The list is read back from the newest mass. Entries can grow by at most
`1/g` at each step. -/
def ratios (g : ℝ) : List ℝ → Prop
  | [] => True
  | [a] => 0 ≤ a
  | a::b::l => 0 ≤ a ∧ a ≤ b ∧ g*b ≤ a ∧ ratios g (b::l)

private theorem third (g a b : ℝ) (l : List ℝ) (hg : 0 < g)
    (h : ratios g (a::b::l)) :
    0 ≤ (l.headD 0) ∧ g^2 * l.headD 0 ≤ a := by
  cases l with
  | nil => simpa [ratios] using h.1
  | cons c l =>
    obtain ⟨ha,hab,hba,hb,hbc,hcb,_⟩ := h
    simp only [List.headD_cons]
    constructor
    · linarith
    · nlinarith only [hba,mul_le_mul_of_nonneg_left hcb hg.le]

private theorem short_channels (g y : ℝ) (hg : 0 < g) (hy : 0 ≤ y) (hy' : y ≤ g^2)
    (l : List ℝ) (h : ratios g l) :
    0 ≤ (channels y l).1 ∧ (channels y l).1 ≤ l.headD 0 ∧
    0 ≤ (channels y l).2 ∧ (channels y l).2 ≤ l.tail.headD 0 := by
  induction l with
  | nil => simp [channels]
  | cons a l ih =>
    cases l with
    | nil => simpa [channels,ratios] using h
    | cons b l =>
      obtain ⟨he,he',ho,ho'⟩ := ih h.2.2.2
      obtain ⟨hhead,hth⟩ := third g a b l hg h
      simp only [List.tail_cons] at ho'
      have hcap : y*(channels y (b::l)).2 ≤ a := calc
        _ ≤ y * l.headD 0 := mul_le_mul_of_nonneg_left ho' hy
        _ ≤ g^2 * l.headD 0 := mul_le_mul_of_nonneg_right hy' hhead
        _ ≤ a := hth
      change 0 ≤ a-y*(channels y (b::l)).2 ∧ _ ≤ a ∧
          0 ≤ (channels y (b::l)).1 ∧ _ ≤ b
      exact ⟨sub_nonneg.mpr hcap,sub_le_self _ (mul_nonneg hy ho),he,he'⟩

private theorem lower_first (g y a : ℝ) (l : List ℝ) (hg : 0 < g)
    (hy : 0 ≤ y) (hy' : y ≤ g^2) (h : ratios g (a::l)) :
    (g^2-y)*a ≤ g^2*(channels y (a::l)).1 := by
  cases l with
  | nil => simp only [channels,mul_zero,sub_zero]; nlinarith only [mul_nonneg hy h]
  | cons b l =>
    obtain ⟨_,_,_,ho'⟩ := short_channels g y hg hy hy' _ h.2.2.2
    obtain ⟨_,hth⟩ := third g a b l hg h
    simp only [List.tail_cons] at ho'
    have hh := (mul_le_mul_of_nonneg_left ho' (sq_nonneg g)).trans hth
    change (g^2-y)*a ≤ g^2*(a-y*(channels y (b::l)).2)
    nlinarith only [mul_le_mul_of_nonneg_left hh hy]

private theorem upper_first (g y a b c : ℝ) (l : List ℝ) (hg : 0 < g)
    (hy : 0 ≤ y) (hy' : y ≤ g^2) (h : ratios g (a::b::c::l)) :
    (channels y (a::b::c::l)).1 ≤ a*(1-y+y^2/g^2) := by
  have hj := lower_first g y c l hg hy hy' h.2.2.2.2.2.2
  have hac := h.2.1.trans h.2.2.2.2.1
  have hadd := mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hy')
  have hm := mul_le_mul_of_nonneg_left (hadd.trans hj) hy
  change a-y*(channels y (c::l)).1 ≤ _
  field_simp [hg.ne']
  nlinarith only [hm]

/-- Four coefficients provide a subtractive term in both channels. The factor
on the right is valid for every longer list, including a missing third term. -/
theorem long_channels (g y a b c d : ℝ) (l : List ℝ) (hg : 0 < g)
    (hy : 0 ≤ y) (hy' : y ≤ g^2) (h : ratios g (a::b::c::d::l)) :
    let p := channels y (a::b::c::d::l)
    p.1^2 + y*p.2^2 ≤ (a^2+y*b^2)*(1-y+y^2/g^2)^2 := by
  obtain ⟨hE,_,hO,_⟩ := short_channels g y hg hy hy' _ h
  have he := upper_first g y a b c (d::l) hg hy hy' h
  have ho := upper_first g y b c d l hg hy hy' h.2.2.2
  change (channels y (a::b::c::d::l)).2 ≤ _ at ho
  have e2 := pow_le_pow_left₀ hE he 2
  have o2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hO ho 2) hy
  dsimp only
  nlinarith only [e2,o2]

#print axioms long_channels
/-- Coefficient history of the recurrence xₙ₊₁ = αₙ d + B xₙ. -/
def descending (α : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => α n :: descending α n

theorem ratios_descending (α : ℕ → ℝ) (g : ℝ)
    (h0 : ∀ n, 0 ≤ α n) (hr : ∀ n, g*α n ≤ α (n+1) ∧ α (n+1) ≤ α n) :
    ∀ n, ratios g (descending α n)
  | 0 => trivial
  | 1 => h0 0
  | n+2 => ⟨h0 _,(hr n).2,(hr n).1,ratios_descending α g h0 hr (n+1)⟩

/-- A pointwise bound on the two channel polynomials integrates against the
actual nonnegative spectral masses. -/
theorem long_run_bound (B : E →ₗ[ℝ] E) (v : E) (β g H : ℝ)
    (hs : ∀ x z, ⟪B x,z⟫ = -⟪x,B z⟫) (hn : ∀ x, ‖B x‖^2 ≤ β*‖x‖^2)
    (a b c d : ℝ) (l : List ℝ) (hr : ratios g (a::b::c::d::l))
    (hg : 0 < g) (hb : β ≤ g^2)
    (hH : ∀ y ∈ Set.Icc 0 β, (a^2+y*b^2)*(1-y+y^2/g^2)^2 ≤ H) :
    ‖run B (a::b::c::d::l) v‖^2 ≤ H*‖v‖^2 := by
  obtain ⟨y,w,hy,hm,he⟩ := finite_spectral_channels B v β hs hn
  rw [he,← hm, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm H]
  apply mul_le_mul_of_nonneg_left _ (hy i).2.2
  exact (long_channels g (y i) a b c d l hg (hy i).1 ((hy i).2.1.trans hb) hr).trans
    (hH _ ⟨(hy i).1,(hy i).2.1⟩)
#print axioms long_run_bound
section Host
open ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath ChenLin.ShortBlock
variable {V : Type*} [Fintype V] [Nonempty V]

/-- The centered kernel acts on ordinary Euclidean coordinates. -/
def hostOperator (K : Kernel V) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun x := WithLp.toLp 2 (applyK (block K) x.ofLp)
  map_add' x y := by
    apply congrArg (WithLp.toLp 2)
    exact applyK_add _ _ _
  map_smul' a x := by
    apply congrArg (WithLp.toLp 2)
    exact applyK_scale _ _ _

private theorem euclidean_pair (x z : EuclideanSpace ℝ V) :
    ⟪x,z⟫ = (Fintype.card V : ℝ)*pair x.ofLp z.ofLp := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [PiLp.inner_apply,pair,avg,mul_comm]
  field_simp

private theorem euclidean_energy (x : EuclideanSpace ℝ V) :
    ‖x‖^2 = (Fintype.card V : ℝ)*energy x.ofLp := by
  rw [← real_inner_self_eq_norm_sq,euclidean_pair]; rfl

theorem host_skew {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) :
    ∀ x z, ⟪hostOperator K x,z⟫ = -⟪x,hostOperator K z⟫ := by
  intro x z
  rw [euclidean_pair,euclidean_pair]
  change _*pair (applyK (block K) x.ofLp) z.ofLp = -(_*pair x.ofLp (applyK (block K) z.ofLp))
  rw [block_adjoint hc x.ofLp z.ofLp]
  ring

/-- Extend the sharp estimate from mean-zero vectors to the full space;
the centered block kills constants. -/
theorem host_bound {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) :
    ∀ x, ‖hostOperator K x‖^2 ≤ min ShortGram.a (1/2-degreeVariance K)*‖x‖^2 := by
  intro x
  let v := x.ofLp
  let m := avg v
  let u := fun i => v i-m
  have hu : avg u = 0 := by dsimp [u,m]; rw [avg_sub,avg_const,sub_self]
  have hsplit : v = fun i => m+u i := by funext i; dsimp [u]; ring
  have himg : applyK (block K) v = applyK (block K) u := by
    conv_lhs => rw [hsplit]
    rw [applyK_add]
    funext i
    simp [applyK,avg_right,block_row hc]
  have he : energy u ≤ energy v := by
    conv_rhs => rw [hsplit,energy_const_add _ _ hu]
    linarith only [sq_nonneg m]
  have ha : 0 ≤ ShortGram.a := by unfold ShortGram.a; positivity
  have hb : energy (applyK (block K) v) ≤ min ShortGram.a (1/2-degreeVariance K)*energy v := by
    rw [min_mul_of_nonneg _ _ (energy_nonneg v)]
    refine le_min ?_ (CenteredEnergy.image_variance_bound hc hr v)
    rw [himg]
    exact (centered_sharp hc hr u hu).trans (mul_le_mul_of_nonneg_left he ha)
  rw [euclidean_energy,euclidean_energy]
  change (Fintype.card V : ℝ)*energy (applyK (block K) v) ≤ _*(_*energy v)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-- The polynomial used in the spectral theorem is exactly the actual centered
homogeneous path message, for each length including zero. -/
theorem centered_run {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2) (n : ℕ) :
    (run (hostOperator K) (descending (mass K) n) (WithLp.toLp 2 (bias K))).ofLp =
      centered K n := by
  induction n with
  | zero =>
    funext i; simp [descending,run,centered,profile,mass,applyWord]
  | succ n ih =>
    rw [(recurrence hc n).2]
    funext i
    change mass K n * bias K i + applyK (block K) _ i = _
    rw [ih]

/-- One spectral measure of total mass equal to the degree variance describes
the normalized energy of every actual homogeneous path message. -/
theorem host_spectral_channels {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) :
    ∃ (y w : Fin (Module.finrank ℝ (EuclideanSpace ℝ V)) → ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ min ShortGram.a (1/2-degreeVariance K) ∧ 0 ≤ w i) ∧
      (∑ i, w i) = degreeVariance K ∧
      ∀ n, energy (centered K n) = ∑ i, w i *
        ((channels (y i) (descending (mass K) n)).1^2 +
         y i*(channels (y i) (descending (mass K) n)).2^2) := by
  classical
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  obtain ⟨y,w,h,hm,he⟩ := finite_spectral_channels (hostOperator K)
    (WithLp.toLp 2 (bias K)) _ (host_skew hc) (host_bound hc hr)
  use y,fun i => w i/N
  refine ⟨fun i => ⟨(h i).1,(h i).2.1,div_nonneg (h i).2.2 hN.le⟩,?_,?_⟩
  · rw [← Finset.sum_div,hm,euclidean_energy,WithLp.ofLp_toLp,bias_energy]
    exact mul_div_cancel_left₀ _ hN.ne'
  · intro n
    have hn := he (descending (mass K) n)
    rw [euclidean_energy,centered_run hc] at hn
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div,← hn]
    exact (mul_div_cancel_left₀ _ hN.ne').symm

private theorem leading_bound (α : ℕ → ℝ) (g y : ℝ) (n : ℕ)
    (hg : 0 < g) (hy : 0 ≤ y) (h0 : ∀ n, 0 ≤ α n) (hr : ∀ n, g*α n ≤ α (n+1)) :
    ((descending α n).headD 0)^2 + y*((descending α n).tail.headD 0)^2 ≤
      (α n)^2*((1+y/g^2)/g^2) := by
  have hfirst (j) : (descending α j).headD 0 ≤ α j/g := by
    cases j with
    | zero => simpa [descending] using div_nonneg (h0 0) hg.le
    | succ j =>
      simp only [descending,List.headD_cons]
      exact (le_div_iff₀ hg).mpr (by simpa only [mul_comm g] using hr j)
  have hsecond : (descending α n).tail.headD 0 ≤ α n/g^2 := by
    cases n with
    | zero => simpa [descending] using div_nonneg (h0 0) (sq_nonneg g)
    | succ j =>
      simp only [descending,List.tail_cons]
      calc
        _ ≤ α j/g := hfirst j
        _ ≤ (α (j+1)/g)/g := div_le_div_of_nonneg_right
          ((le_div_iff₀ hg).mpr (by simpa only [mul_comm g] using hr j)) hg.le
        _ = _ := by ring
  have hn (k : ℕ) : 0 ≤ (descending α k).headD 0 := by
    cases k <;> simp [descending,h0]
  have hn' : 0 ≤ (descending α n).tail.headD 0 := by
    cases n with
    | zero => simp [descending]
    | succ k => exact hn k
  calc
    _ ≤ (α n/g)^2 + y*(α n/g^2)^2 := add_le_add
      (pow_le_pow_left₀ (hn _) (hfirst n) 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn' hsecond 2) hy)
    _ = _ := by ring

/-- For low-variance kernels the only remaining input to the energy bound is
a scalar certificate on the interval of spectral frequencies. Setting
`useLong` to true uses the sharpened two-channel envelope from length four. -/
theorem host_channel_bound {K : Kernel V} (hc : ∀ i j, K i j + K j i = 2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ≤ 1/4)
    (n : ℕ) (useLong : Bool) (hlen : useLong = true → 4 ≤ n) (U : ℝ)
    (hU : ∀ y ∈ Set.Icc 0 (min ShortGram.a (1/2-degreeVariance K)),
      let g := MassRatios.lowerRatio (degreeVariance K)
      (1+y/g^2)/g^2 * (if useLong then 1-y+y^2/g^2 else 1)^2 ≤ U) :
    energy (centered K n) ≤ (mass K n)^2*degreeVariance K*U := by
  let g := MassRatios.lowerRatio (degreeVariance K)
  have hg : 0 < g := by unfold g MassRatios.lowerRatio; positivity
  have hcap : 1/2-degreeVariance K ≤ g^2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1-4*degreeVariance K by linarith only [hq])
    have hp := Real.sqrt_nonneg (1-4*degreeVariance K)
    unfold g MassRatios.lowerRatio; nlinarith only [hs,hp]
  have ha := MassRatios.adjacent_small_variance hc hr hq
  have hist := ratios_descending (mass K) g (fun j => (ha j).1) (fun j => (ha j).2) n
  obtain ⟨y,w,hw,hm,he⟩ := host_spectral_channels hc hr
  rw [he,← hm,mul_right_comm,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm _ (w i)]
  apply mul_le_mul_of_nonneg_left _ (hw i).2.2
  have hy := (hw i).1
  have hy' := (hw i).2.1.trans ((min_le_right ..).trans hcap)
  have hu := hU (y i) ⟨hy,(hw i).2.1⟩
  change (1+y i/g^2)/g^2*(if useLong then 1-y i+y i^2/g^2 else 1)^2 ≤ U at hu
  have head := leading_bound (mass K) g (y i) n hg hy (fun j => (ha j).1) (fun j => (ha j).2.1)
  cases useLong with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,one_pow,mul_one] at hu
    obtain ⟨hp,hp',hz,hz'⟩ := short_channels g (y i) hg hy hy' _ hist
    exact (add_le_add (pow_le_pow_left₀ hp hp' 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) hy)).trans
      (head.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
  | true =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hlen rfl)
    rw [Nat.add_comm 4 k] at *
    have hlong := long_channels g (y i) (mass K (k+3)) (mass K (k+2))
      (mass K (k+1)) (mass K k) (descending (mass K) k) hg hy hy' hist
    simp only [descending,List.headD_cons,List.tail_cons] at head
    simp only [↓reduceIte] at hu
    exact hlong.trans ((mul_le_mul_of_nonneg_right head (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)))

#print axioms host_channel_bound
#print axioms host_spectral_channels
end Host

end
end ChenLin.SpectralChannels
