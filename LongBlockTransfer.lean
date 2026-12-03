import SpectralChannels
import GramCompression

/-! Geometric bound for long directed transfer blocks on a finite host. -/
namespace ChenLin.LongBlock
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
  ChenLin.ShortBlock ChenLin.GramSchur ChenLin.GramCompression ChenLin.SpectralChannels
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem switched_word (K : Kernel V) (b : Bool) (n : ℕ) (f : V → ℝ) :
    applyWord (step K b) (List.replicate n true) f = applyWord K (List.replicate n b) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,applyWord,step,ih]

omit [Nonempty V] in
theorem switched_mass (K : Kernel V) (b : Bool) (n : ℕ) :
    mass (step K b) n = mass K n := by
  cases b with
  | true => rfl
  | false =>
    unfold mass profile
    rw [switched_word,← one_pair,word_adjoint]
    simp only [adj,List.reverse_replicate,List.map_replicate,Bool.not_false,pair,mul_one]

theorem switched_variance {K : Kernel V} (hc : ∀ i j, K i j+K j i=2) (b : Bool) :
    degreeVariance (step K b) = degreeVariance K := by
  cases b
  · exact transpose_variance hc
  · rfl

/-- The scalar channels bound the centered endpoint in either orientation,
with the same mass and variance. -/
theorem endpoint {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ≤ 1/4)
    (b : Bool) (n : ℕ) (long : Bool) (hlen : long=true → 4≤n) (H : ℝ) (hH : 0≤H)
    (hcert : ∀ y ∈ Set.Icc 0 (min ShortGram.a (1/2-degreeVariance K)),
      let g := MassRatios.lowerRatio (degreeVariance K)
      (1+y/g^2)/g^2 * (if long then 1-y+y^2/g^2 else 1)^2 ≤ H^2) :
    rms (center (rooted K (List.replicate n b))) ≤ H*mass K n*Real.sqrt (degreeVariance K) := by
  let L := step K b
  have hl (i j) : L i j+L j i=2 := by cases b <;> exact hc _ _
  have hr' (i j) : L i j ∈ Set.Icc 0 2 := by cases b <;> exact hr _ _
  have hv := switched_variance hc b
  change degreeVariance L=degreeVariance K at hv
  have hrow : center (rooted K (List.replicate n b)) = centered L n := by
    rw [← apply_one,← switched_word]
    rfl
  have he := host_channel_bound hl hr' (hv ▸ hq) n long hlen (H^2) (hv ▸ hcert)
  rw [hv,switched_mass] at he
  rw [hrow]
  have hn := (MassRatios.adjacent_small_variance hc hr hq n).1
  have hq0 : 0≤degreeVariance K := average_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hH hn) (Real.sqrt_nonneg _))
  rw [rms_sq,mul_pow,mul_pow,Real.sq_sqrt hq0]
  linarith only [he]

private theorem rms_block {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) {ρ : ℝ} (hρ : 0≤ρ)
    (hcap : min ShortGram.a (1/2-degreeVariance K) ≤ ρ^2) (u : V → ℝ) (hu : avg u=0) :
    rms (applyK (block K) u) ≤ ρ*rms u := by
  apply le_of_sq_le_sq _ (show 0 ≤ ρ*rms u from mul_nonneg hρ (Real.sqrt_nonneg _))
  rw [mul_pow,rms_sq,rms_sq]
  exact (centered_min hc hr u hu).trans (mul_le_mul_of_nonneg_right hcap (energy_nonneg u))

/-- The finite geometric convolution solves the one-step estimate exactly.
For n=0 the segment has length one and the correction sum is empty. -/
theorem compression_geometric {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (R ρ H : ℝ) (hρ : 0≤ρ) (hR : ρ<R)
    (hcap : min ShortGram.a (1/2-degreeVariance K) ≤ ρ^2)
    (hrow : ∀ n, rms (backRow K (n+1)) ≤ H*R^n*Real.sqrt (degreeVariance K))
    (u : V → ℝ) (hu : avg u=0) (n : ℕ) :
    let D := degreeVariance K * H/(R-ρ)
    rms (center (applyWord K (List.replicate (n+1) true) u)) ≤
      (D*R^n + ρ^n*(ρ-D))*rms u := by
  let D := degreeVariance K*H/(R-ρ)
  have hD : D*(R-ρ)=degreeVariance K*H := div_mul_cancel₀ _ (sub_pos.mpr hR).ne'
  have hb : rms (bias K) = Real.sqrt (degreeVariance K) := by
    change Real.sqrt (energy (bias K)) = _; rw [bias_energy]
  have hq0 : 0≤degreeVariance K := average_nonneg fun _ => sq_nonneg _
  have hs := Real.sq_sqrt hq0
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,one_mul,add_sub_cancel]
    have he : center (applyWord K (List.replicate 1 true) u) = applyK (block K) u := by
      change center (applyK K u)=_
      rw [center_apply hc,hu]
      have hv : center u=u := by funext i; simp [center,hu]
      simp [hv]
    rw [he]
    exact rms_block hc hr hρ hcap u hu
  | succ n ih =>
    let v := applyWord K (List.replicate (n+1) true) u
    have hm : |avg v| ≤ H*R^n*Real.sqrt (degreeVariance K)*rms u := by
      have he := mean_output K (List.replicate (n+1) true) u hu
      simp only [adj,List.reverse_replicate,List.map_replicate,Bool.not_true] at he
      change avg v=pair (backRow K (n+1)) u at he
      rw [he]
      exact (abs_pair_le _ _).trans (mul_le_mul_of_nonneg_right (hrow n) (Real.sqrt_nonneg _))
    have he : center (applyWord K (List.replicate (n+1+1) true) u) = center (applyK K v) := by
      rw [List.replicate_succ]; rfl
    rw [he,center_apply hc]
    apply (rms_linear _ _ _).trans
    rw [hb]
    have hbnd := rms_block hc hr hρ hcap _ (center_mean v)
    change rms (center v) ≤ (D*R^n + ρ^n*(ρ-D))*rms u at ih
    have hsum := add_le_add (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (degreeVariance K)))
      (hbnd.trans (mul_le_mul_of_nonneg_left ih hρ))
    apply hsum.trans_eq
    change _ = (D*R^(n+1)+ρ^(n+1)*(ρ-D))*rms u
    rw [pow_succ R,pow_succ ρ]
    have hx : H*R^n*Real.sqrt (degreeVariance K)*rms u*Real.sqrt (degreeVariance K) =
        degreeVariance K*H*R^n*rms u := by
      linear_combination H*R^n*rms u*hs
    rw [hx,← hD]; ring

/-- The square of the symmetric 2 by 2 comparison matrix has operator
norm at most L² when the scalar Schur certificate for L holds. -/
theorem matrix_norm {z D L : ℝ} (hD0 : 0≤D) (h1 : 1≤L) (hD : D≤L)
    (hdet : z^2 ≤ (L-1)*(L-D)) (x y : ℝ) :
    (x+z*y)^2+(z*x+D*y)^2 ≤ L^2*(x^2+y^2) := by
  have hL0 : 0≤L := by linarith
  have hA : 1+z^2 ≤ L^2 := by
    have hh := mul_le_mul_of_nonneg_left (show L-D≤L+1 by linarith) (sub_nonneg.mpr h1)
    nlinarith only [hh,hdet]
  have hC : D^2+z^2 ≤ L^2 := by
    have hh := mul_le_mul_of_nonneg_right (show L-1≤L+D by linarith) (sub_nonneg.mpr hD)
    nlinarith only [hh,hdet]
  have hplus : 0≤(L+1)*(L+D)-z^2 := by
    have hh := mul_le_mul (show L-1≤L+1 by linarith) (show L-D≤L+D by linarith)
      (sub_nonneg.mpr hD) (by linarith)
    linarith
  have hh : (z*(1+D))^2 ≤ (L^2-(1+z^2))*(L^2-(D^2+z^2)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdet) hplus]
  rcases eq_or_lt_of_le hA with he|hlt
  · rw [← he] at hh
    have hz : z*(1+D)=0 := by nlinarith only [hh,sq_nonneg (z*(1+D))]
    have eq : (x+z*y)^2+(z*x+D*y)^2 = (1+z^2)*x^2+2*(z*(1+D))*x*y+(D^2+z^2)*y^2 := by ring
    rw [eq,hz,he]
    nlinarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg y)]
  · have hu := ShortGram.schur hlt hh x y
    nlinarith only [hu]

/-- For the endpoint column the positive semidefinite enlargement saves one
power of the tested Schur bound. -/
theorem endpoint_matrix {z D L : ℝ} (hz : z^2≤D) (h1 : 1≤L)
    (hdet : z^2≤(L-1)*(L-D)) : 1+z^2 ≤ L := by
  by_contra! hf
  have h := mul_le_mul_of_nonneg_left (show L-D≤1 by linarith) (sub_nonneg.mpr h1)
  linarith

/-- A two-coordinate Schur certificate bounds the all-input transfer on an
arbitrary word. Each input coordinate is measured using the uniform norm. -/
theorem comparison (K : Kernel V) (w : List Bool) (s z D L : ℝ) (hs : 0≤ s)
    (hD0 : 0≤D) (h1 : 1≤L) (hD : D≤L) (hdet : z^2≤(L-1)*(L-D))
    (hm : |avg (rooted K w)|≤ s)
    (hcol : rms (center (rooted K w)) ≤ s*z)
    (hrow : rms (center (rooted K (adj w))) ≤ s*z)
    (hcomp : ∀ u : V → ℝ, avg u=0 → rms (center (applyWord K w u)) ≤ s*D*rms u)
    (f : V → ℝ) : rms (applyWord K w f) ≤ s*L*rms f := by
  let m := avg f
  let v := center f
  let p := rooted K w
  let o := applyWord K w v
  have hv : avg v=0 := center_mean f
  have hout : applyWord K w f=fun i => m*p i+o i := by
    conv_lhs => rw [show f=fun i => m*(1:ℝ)+v i by simpa [m,v] using reassemble f]
    rw [word_linear,apply_one]
  have hmean : |avg (applyWord K w f)| ≤ s*(|m|+z*rms v) := by
    rw [hout,avg_add,avg_scale]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have h := (abs_pair_le (center (rooted K (adj w))) v).trans
      (mul_le_mul_of_nonneg_right hrow (show 0≤rms v from Real.sqrt_nonneg _))
    rw [← mean_output K w v hv] at h
    change |m| * |avg p|+|avg o| ≤ _
    nlinarith only [h,mul_le_mul_of_nonneg_left hm (abs_nonneg m)]
  have cen : center (applyWord K w f) = fun i => m*center p i+center o i := by
    rw [hout]; funext i; simp only [center,avg_add,avg_scale]; ring
  have hcenter : rms (center (applyWord K w f)) ≤ s*(z*|m|+D*rms v) := by
    rw [cen]; apply (rms_linear _ _ _).trans
    change |m| * rms (center p)+rms (center o) ≤ _
    nlinarith only [hcomp v hv,mul_le_mul_of_nonneg_left hcol (abs_nonneg m)]
  have hi := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hmean 2)
    (pow_le_pow_left₀ (show 0≤rms (center (applyWord K w f)) from Real.sqrt_nonneg _) hcenter 2)
  have hnorm := mul_le_mul_of_nonneg_left (matrix_norm hD0 h1 hD hdet |m| (rms v)) (sq_nonneg s)
  rw [sq_abs,rms_sq] at hi
  rw [sq_abs,rms_sq] at hnorm
  apply le_of_sq_le_sq _ (show 0≤ s*L*rms f from mul_nonneg (mul_nonneg hs (by linarith)) (Real.sqrt_nonneg _))
  rw [rms_sq,split_energy (applyWord K w f),mul_pow,mul_pow,rms_sq,split_energy f]
  change _ ≤ s^2*L^2*(m^2+energy v)
  nlinarith only [hi,hnorm]

private theorem cutoff {ρ R A D : ℝ} (hρ : 0≤ρ) (hR : ρ<R) (k n : ℕ) (hkn : k≤n)
    (hD : A+(ρ/R)^k*max (ρ-A) 0 ≤ D) : A*R^n+ρ^n*(ρ-A) ≤ R^n*D := by
  have hR0 := lt_of_le_of_lt hρ hR
  have hr0 := div_nonneg hρ hR0.le
  have hr1 := (div_le_one hR0).mpr hR.le
  have hb := (mul_le_mul_of_nonneg_left (le_max_left (ρ-A) 0) (pow_nonneg hr0 n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 hkn) (le_max_right (ρ-A) 0))
  have hscaled := mul_le_mul_of_nonneg_left (show A+(ρ/R)^n*(ρ-A) ≤ D from by linarith)
    (pow_nonneg hR0.le n)
  rw [div_pow] at hscaled
  have hRn : R^n≠0 := (pow_pos hR0 n).ne'
  have hx : R^n*(ρ^n/R^n)=ρ^n := by field_simp
  rwa [mul_add,← mul_assoc,hx,mul_comm (R^n) A] at hscaled

/-- A numerical envelope can use either the length-four cancellation or the
ordinary channel bound for the two off-diagonal entries. -/
def envelope (q H : ℝ) (long : Bool) : Prop :=
  ∀ y ∈ Set.Icc 0 (min ShortGram.a (1/2-q)),
    let g := MassRatios.lowerRatio q
    (1+y/g^2)/g^2*(if long then 1-y+y^2/g^2 else 1)^2 ≤ H^2

/-- All finite-kernel long-block and endpoint bounds from a single scalar
certificate. The cutoff k and index n refer to lengths k+1 and n+1. -/
theorem long_blocks {K : Kernel V} (hc : ∀ i j, K i j+K j i=2)
    (hr : ∀ i j, K i j ∈ Set.Icc 0 2) (hq : degreeVariance K ≤ 1/4)
    (R ρ H J D L : ℝ) (k : ℕ) (long : Bool) (hlen : long=true → 4≤k+1)
    (hρ : 0≤ρ) (hR : ρ<R)
    (hcap : min ShortGram.a (1/2-degreeVariance K) ≤ ρ^2)
    (hH : 0≤H) (hJ : 0≤J)
    (hcert : envelope (degreeVariance K) H false) (hsharp : envelope (degreeVariance K) J long)
    (hgeom : ∀ i, mass K (i+1) ≤ R^i)
    (hcut : let A := degreeVariance K*H/(R-ρ); A+(ρ/R)^k*max (ρ-A) 0 ≤ D)
    (hpos : (J*Real.sqrt (degreeVariance K))^2≤D) (h1 : 1≤L) (hD : D≤L)
    (hdet : (J*Real.sqrt (degreeVariance K))^2 ≤ (L-1)*(L-D))
    (b : Bool) (n : ℕ) (hkn : k≤n) :
    (∀ f : V → ℝ, rms (applyWord K (List.replicate (n+1) b) f) ≤ R^n*L*rms f) ∧
      energy (rooted K (List.replicate (n+1) b)) ≤ (R^n)^2*L := by
  let q := degreeVariance K
  let z := J*Real.sqrt q
  let p := rooted K (List.replicate (n+1) b)
  have hR0 := lt_of_le_of_lt hρ hR
  have hRn := pow_nonneg hR0.le n
  have e1 (s : Bool) (i : ℕ) (t : Bool) (ht : t=true → 4≤ i+1)
      (C : ℝ) (hC : 0≤C) (he : envelope q C t) :
      rms (center (rooted K (List.replicate (i+1) s))) ≤ R^i*(C*Real.sqrt q) := by
    apply (endpoint hc hr hq s _ t ht C hC he).trans
    have hm := mul_le_mul_of_nonneg_left (hgeom i) hC
    have hx := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg q)
    linarith only [hx]
  have ea (s : Bool) := e1 s n long (fun h => (hlen h).trans (by omega)) J hJ hsharp
  have hm : |avg p|≤R^n := by
    have he : avg p = mass K (n+1) := by
      rw [← switched_mass K b]; unfold mass profile; rw [switched_word,apply_one]
    rw [he,abs_of_nonneg (MassRatios.adjacent_small_variance hc hr hq _).1]
    exact hgeom n
  constructor
  · let T := step K b
    have ht (i j) : T i j+T j i=2 := by cases b <;> exact hc _ _
    have hrt (i j) : T i j ∈ Set.Icc 0 2 := by cases b <;> exact hr _ _
    have hv : degreeVariance T=q := switched_variance hc b
    have hrow (i : ℕ) : rms (backRow T (i+1)) ≤ H*R^i*Real.sqrt (degreeVariance T) := by
      have e := e1 (!b) i false (by simp) H hH hcert
      have hb : rooted T (List.replicate (i+1) false)=rooted K (List.replicate (i+1) (!b)) := by
        rw [← apply_one,← switched_word,← apply_one K,← switched_word K (!b)]
        cases b <;> rfl
      rw [backRow,hb,hv]
      linarith only [e]
    intro f
    apply comparison K _ (R^n) z D L hRn ((sq_nonneg _).trans hpos) h1 hD hdet hm (ea b) _ _ f
    · simpa only [adj,List.reverse_replicate,List.map_replicate] using (ea (!b))
    · intro v hv0
      rw [← switched_word]
      have hj := compression_geometric ht hrt R ρ H hρ hR (hv ▸ hcap) hrow v hv0 n
      rw [hv] at hj
      exact hj.trans (mul_le_mul_of_nonneg_right (cutoff hρ hR k n hkn hcut) (Real.sqrt_nonneg _))
  · have h1c := endpoint_matrix hpos h1 hdet
    have e := pow_le_pow_left₀ (show 0≤rms (center p) from Real.sqrt_nonneg _) (ea b) 2
    have hm2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [rms_sq] at e
    rw [sq_abs] at hm2
    rw [split_energy]
    change (avg p)^2+energy (center p) ≤ _
    nlinarith only [hm2,e,mul_le_mul_of_nonneg_left h1c (sq_nonneg (R^n))]

/-- It suffices to compare the length-dependent power laws at the cutoff. -/
theorem propagate_rates {R S L P : ℝ} (hR : 0≤R) (hS : 0<S) (hrs : R≤S)
    (k n : ℕ) (hkn : k≤n) (hcut : R^k*L ≤ S^((k:ℝ)+1-P)) :
    R^n*L ≤ S^((n:ℝ)+1-P) ∧
      (R^n)^2*L ≤ (S^((n:ℝ)+1-(P+1)/2))^2 := by
  have hop : R^n*L ≤ S^((n:ℝ)+1-P) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hmul := mul_le_mul hcut (pow_le_pow_left₀ hR hrs r) (pow_nonneg hR r)
      (Real.rpow_nonneg hS.le _)
    rw [pow_add]
    calc
      _ = R^k*L*R^r := by ring
      _ ≤ _ := hmul
      _ = _ := by
        rw [← Real.rpow_natCast S r,← Real.rpow_add hS,Nat.cast_add]
        congr 1; ring
  refine ⟨hop,?_⟩
  have he := mul_le_mul hop (pow_le_pow_left₀ hR hrs n) (pow_nonneg hR n)
    (Real.rpow_nonneg hS.le _)
  calc
    _ = R^n*L*R^n := by ring
    _ ≤ _ := he
    _ = _ := by
      rw [← Real.rpow_natCast S n,← Real.rpow_add hS,← Real.rpow_two,← Real.rpow_mul hS.le]
      congr 1; ring

omit [Nonempty V] in
/-- Convert a cutoff certificate to the exact ordinary and endpoint exponents
used for concatenating homogeneous segments. -/
theorem exact_rates (K : Kernel V) (b : Bool) (k n : ℕ) (hkn : k≤n)
    {R S L P : ℝ} (hR : 0≤R) (hS : 0<S) (hrs : R≤S)
    (hcut : R^k*L ≤ S^((k:ℝ)+1-P))
    (h : (∀ f : V → ℝ, rms (applyWord K (List.replicate (n+1) b) f) ≤ R^n*L*rms f) ∧
      energy (rooted K (List.replicate (n+1) b)) ≤ (R^n)^2*L) :
    (∀ f : V → ℝ, rms (applyWord K (List.replicate (n+1) b) f) ≤ S^((n:ℝ)+1-P)*rms f) ∧
      rms (rooted K (List.replicate (n+1) b)) ≤ S^((n:ℝ)+1-(P+1)/2) := by
  obtain ⟨hop,hend⟩ := propagate_rates hR hS hrs k n hkn hcut
  refine ⟨fun f => (h.1 f).trans (mul_le_mul_of_nonneg_right hop (Real.sqrt_nonneg _)),?_⟩
  exact le_of_sq_le_sq ((rms_sq _).le.trans (h.2.trans hend)) (Real.rpow_nonneg hS.le _)

#print axioms exact_rates
#print axioms long_blocks
#print axioms matrix_norm
#print axioms comparison
#print axioms endpoint
#print axioms compression_geometric
end
end ChenLin.LongBlock
