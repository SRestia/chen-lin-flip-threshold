import LongBlockTransfer
import LongBoxInequalities

/-! Sound rational enclosures for the low-variance long-block comparison. -/
namespace ChenLin.LongBoxes
open ChenLin.MassRatios ChenLin.LongBlock
noncomputable section

private theorem slice (h y : ℝ) (_hh : 0≤h) (n : ℕ) (hn : 0<n)
    (hy : 0≤y) (hyn : y≤(n:ℝ)*h) :
    ∃ i : Fin n, (i:ℝ)*h≤y ∧ y≤((i:ℝ)+1)*h := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases ht : (n:ℝ)*h≤y
    · exact ⟨⟨n,by omega⟩,ht,by simpa using hyn⟩
    · have hn0 : 0<n := by
        by_contra! hn0
        have h := Nat.eq_zero_of_le_zero hn0
        subst n; simp at ht; linarith
      obtain ⟨i,hi,hi'⟩ := ih hn0 (le_of_not_ge ht)
      exact ⟨⟨i.val,by omega⟩,hi,hi'⟩

/-- A rational lower enclosure of the square root at the upper q endpoint
provides a common lower enclosure for g(q). -/
theorem ratio_floor {q hi t : ℝ} (hq : q≤hi) (ht : t^2≤1-4*hi) :
    (1+t)/2 ≤ lowerRatio q := by
  have hd : 0≤1-4*q := by linarith only [sq_nonneg t,ht,hq]
  have h := Real.sq_sqrt hd
  have hp := Real.sqrt_nonneg (1-4*q)
  unfold lowerRatio
  nlinarith only [h,hp,ht,hq,sq_nonneg t]

private theorem divsq {x X g G : ℝ} (hx : 0≤x) (hxX : x≤X) (hG : 0<G) (hGg : G≤g) :
    x/g^2≤X/G^2 := by
  exact div_le_div₀ (le_trans hx hxX) hxX (sq_pos_of_pos hG) (pow_le_pow_left₀ hG.le hGg 2)

private theorem ordinary {q g b y : ℝ} (hg : 0<g) (hgq : g≤lowerRatio q)
    (hy : 0≤y) (hyb : y≤b) :
    (1+y/(lowerRatio q)^2)/(lowerRatio q)^2 ≤ (1+b/g^2)/g^2 := by
  exact divsq (by positivity) (by linarith [divsq hy hyb hg hgq]) hg hgq

theorem ordinary_box {q g b H : ℝ} (hg : 0<g) (hgq : g≤lowerRatio q)
    (hb : min ShortGram.a (1/2-q)≤b) (hH : (1+b/g^2)/g^2≤H^2) : envelope q H false := by
  intro y hy
  simpa only [Bool.false_eq_true,↓reduceIte,one_pow,mul_one] using
    (ordinary hg hgq hy.1 (hy.2.trans hb)).trans hH

/-- A finite partition of the squared frequency interval. All tests in
hboxes are rational when the box endpoints and H are rational. -/
theorem sliced_box {q g h H : ℝ} (hg : 0<g) (hgq : g≤lowerRatio q)
    (_hh : 0≤h) (n : ℕ) (hn : 0<n) (hb : min ShortGram.a (1/2-q)≤(n:ℝ)*h)
    (hboxes : ∀ i : Fin n,
      let l := (i:ℝ)*h
      let u := ((i:ℝ)+1)*h
      (1+u/g^2)/g^2*(1-l+u^2/g^2)^2≤H^2) : envelope q H true := by
  intro y hy
  obtain ⟨i,hil,hiu⟩ := slice h y _hh n hn hy.1 (hy.2.trans hb)
  let l := (i:ℝ)*h
  let u := ((i:ℝ)+1)*h
  have he := ordinary hg hgq hy.1 hiu
  have hd := divsq (sq_nonneg y) (pow_le_pow_left₀ hy.1 hiu 2) hg hgq
  have hA : 0≤1-y+y^2/(lowerRatio q)^2 := by
    have hya := hy.2.trans (min_le_left ..)
    have hsq := div_nonneg (sq_nonneg y) (sq_nonneg (lowerRatio q))
    linarith only [hya,ShortGram.a_bounds.2,hsq]
  have hB : 1-y+y^2/(lowerRatio q)^2 ≤ 1-l+u^2/g^2 := by
    change l≤y at hil; change y^2/(lowerRatio q)^2≤u^2/g^2 at hd
    linarith
  exact (mul_le_mul he (pow_le_pow_left₀ hA hB 2) (sq_nonneg _) (by positivity)).trans (hboxes i)

/-- The ordinary alternative can be used for the tightened envelope because
the alternating-channel factor lies in the unit interval on the true support. -/
theorem ordinary_to_long {q H : ℝ} (hq : q≤1/4) (h : envelope q H false) : envelope q H true := by
  intro y hy
  let g := lowerRatio q
  have hg : 0<g := by dsimp [g,lowerRatio]; positivity
  have hd := Real.sq_sqrt (show 0≤1-4*q by linarith only [hq])
  have hs := Real.sqrt_nonneg (1-4*q)
  have hcap : 1/2-q ≤ g^2 := by dsimp [g,lowerRatio]; nlinarith only [hs,hd]
  have hy' := hy.2.trans ((min_le_right ..).trans hcap)
  have hA : 0≤1-y+y^2/g^2 := by
    have ht := hy.2.trans (min_le_left ..)
    have hsq := div_nonneg (sq_nonneg y) (sq_nonneg g)
    linarith only [ht,ShortGram.a_bounds.2,hsq]
  have hB : 1-y+y^2/g^2≤1 := by
    have hu : y^2/g^2 ≤ y := (div_le_iff₀ (sq_pos_of_pos hg)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hy' hy.1])
    linarith
  have hu := h y hy
  change (1+y/g^2)/g^2*(if false=true then _ else 1)^2≤H^2 at hu
  simp only [Bool.false_eq_true,↓reduceIte,one_pow,mul_one] at hu
  change (1+y/g^2)/g^2*(1-y+y^2/g^2)^2≤H^2
  have hu0 : 0≤(1+y/g^2)/g^2 := div_nonneg (by linarith only [div_nonneg hy.1 (sq_nonneg g)]) (sq_nonneg g)
  exact (mul_le_of_le_one_right hu0 (by simpa using pow_le_pow_left₀ hA hB 2)).trans hu

/-- The linear-in-q Schur test supports the near-zero boxes, including q=0. -/
theorem scaled_schur {q lo Z D e : ℝ} (hq : 0≤q) (hlo : lo≤q)
    (he : 0≤e) (hdet : Z≤e*(1+lo*e-D)) (hD : D≤1+lo*e) :
    1≤1+q*e ∧ D≤1+q*e ∧ q*Z≤(1+q*e-1)*(1+q*e-D) := by
  have hm := mul_le_mul_of_nonneg_right hlo he
  refine ⟨by linarith only [mul_nonneg hq he],by linarith,?_⟩
  have htest := hdet.trans (mul_le_mul_of_nonneg_left (by linarith only [hm] :
    1+lo*e-D≤1+q*e-D) he)
  nlinarith only [mul_le_mul_of_nonneg_left htest hq]

/-- The box maxima required by the sharpened finite-host certificate. -/
def ordinarySq (g b : ℝ) := (1+b/g^2)/g^2
def longSq (g b : ℝ) := min (ordinarySq g b)
  (max 1 (LongBoxInequalities.channelShape (g^2) b)/g^2)

theorem envelope_box {q g b H Z : ℝ} (hq : q≤1/4)
    (hg : 0<g) (hg1 : g≤1) (hgq : g≤lowerRatio q)
    (hb : min ShortGram.a (1/2-q)≤b) (hb1 : b≤1/2)
    (hH : ordinarySq g b≤H^2) (hZ : 0≤Z) (hJ : longSq g b≤Z) :
    envelope q H false ∧ envelope q (Real.sqrt Z) true := by
  refine ⟨ordinary_box hg hgq hb hH,?_⟩
  have hg2 : g^2≤1 := by simpa using pow_le_pow_left₀ hg.le hg1 2
  intro y hy
  let E := (1+y/(lowerRatio q)^2)/(lowerRatio q)^2*(1-y+y^2/(lowerRatio q)^2)^2
  change E≤Real.sqrt Z^2
  rw [Real.sq_sqrt hZ]
  apply le_trans _ hJ
  apply le_min
  · have ht : 0≤ordinarySq g b := by
      have hb0 := hy.1.trans (hy.2.trans hb)
      unfold ordinarySq; positivity
    have ht' := ordinary_to_long hq (ordinary_box hg hgq hb
      (H:=Real.sqrt (ordinarySq g b)) (by rw [Real.sq_sqrt ht]; exact le_rfl))
      y hy
    rwa [Real.sq_sqrt ht] at ht'
  · have hyb := hy.2.trans hb
    have hA : 0≤1-y+y^2/(lowerRatio q)^2 := by
      have hsq := div_nonneg (sq_nonneg y) (sq_nonneg (lowerRatio q))
      linarith only [hyb,hb1,hsq]
    have hd := divsq (sq_nonneg y) (le_refl (y^2)) hg hgq
    have hB : 1-y+y^2/(lowerRatio q)^2≤1-y+y^2/g^2 := by linarith
    have hh := ordinary hg hgq hy.1 (le_refl y)
    have hm := mul_le_mul hh (pow_le_pow_left₀ hA hB 2) (sq_nonneg _) (by
      have h0 := hy.1; positivity)
    have he := LongBoxInequalities.shape_endpoints (sq_pos_of_pos hg) hg2 hb1 ⟨hy.1,hyb⟩
    apply hm.trans
    calc
      _ = LongBoxInequalities.channelShape (g^2) y / g^2 := by
        unfold LongBoxInequalities.channelShape; ring
      _ ≤ _ := div_le_div_of_nonneg_right he (sq_nonneg _)

private theorem interpolation {A B ρ t T : ℝ} (hAB : A≤B)
    (ht0 : 0≤t) (ht1 : t≤1) (htT : t≤T) :
    A+t*max (ρ-A) 0 ≤ B+T*max (ρ-B) 0 := by
  have ht := mul_le_mul_of_nonneg_right htT (le_max_right (ρ-B) 0)
  by_cases h : ρ≤A
  · rw [max_eq_right (by linarith)]
    linarith only [hAB,mul_nonneg (ht0.trans htT) (le_max_right (ρ-B) 0)]
  · rw [max_eq_left (by linarith)]
    have h1 := mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (ρ-B) 0) ht0
    nlinarith only [h1,h2,ht]

/-- The geometric interpolation and the three Schur conditions hold for each
real q and R in the supplied rational parameter box. -/
theorem parameters {q lo hi R r ρ H Z D gain : ℝ}
    (hq : 0≤q) (hlq : lo≤q) (hqh : q≤hi)
    (hρ : 0≤ρ) (hr : ρ<r) (hrR : r≤R) (hH : 0≤H) (hZ : 0≤Z)
    (k : ℕ)
    (hgeom : let A := hi*H/(r-ρ); A+(ρ/r)^k*max (ρ-A) 0 ≤ D)
    (hPSD : hi*Z ≤ D) (he : 0≤gain) (hD : D≤1+lo*gain)
    (hSchur : Z ≤ gain*(1+lo*gain-D)) :
    (let A := q*H/(R-ρ); A+(ρ/R)^k*max (ρ-A) 0 ≤ D) ∧
      (Real.sqrt Z*Real.sqrt q)^2≤D ∧
      1≤1+q*gain ∧ D≤1+q*gain ∧
      (Real.sqrt Z*Real.sqrt q)^2≤(1+q*gain-1)*(1+q*gain-D) := by
  have hr0 := lt_of_le_of_lt hρ hr
  have hR0 := lt_of_lt_of_le hr0 hrR
  have hA := div_le_div₀ (mul_nonneg (hq.trans hqh) hH)
    (mul_le_mul_of_nonneg_right hqh hH) (sub_pos.mpr hr) (by linarith only [hrR] : r-ρ≤R-ρ)
  have ht0 := div_nonneg hρ hR0.le
  have ht1 := (div_le_one hR0).mpr (hr.le.trans hrR)
  have ht := div_le_div_of_nonneg_left hρ hr0 hrR
  refine ⟨(interpolation hA (pow_nonneg ht0 k) (pow_le_one₀ ht0 ht1) (pow_le_pow_left₀ ht0 ht k)).trans hgeom,?_⟩
  rw [mul_pow,Real.sq_sqrt hZ,Real.sq_sqrt hq,mul_comm Z q]
  exact ⟨(mul_le_mul_of_nonneg_right hqh hZ).trans hPSD,scaled_schur hq hlq he hSchur hD⟩

theorem support_box {q lo : ℝ} (hlq : lo≤q) :
    min ShortGram.a (1/2-q) ≤ min (0.637^2) (1/2-lo) := by
  apply le_min
  · exact (min_le_left ..).trans (by linarith only [ShortGram.a_bounds.2] : ShortGram.a≤0.637^2)
  · exact (min_le_right ..).trans (by linarith)

/-- All uses of a rational row in the finite-kernel comparison. The
geometric mean bound and the exponent comparison are the two rate inputs.
The remaining inequalities are evaluated at the rational row endpoints. -/
theorem finite_box {V : Type*} [Fintype V] [Nonempty V] {K : PurePath.Kernel V}
    (hc : ∀ i j,K i j+K j i=2) (hrange : ∀ i j,K i j∈Set.Icc 0 2)
    (q : ℝ) (hqeq : q=SegmentLower.degreeVariance K) (hq : q≤1/4)
    (lo hi R r S P ρ H g Z D gain : ℝ) (k : ℕ) (hk : 4≤k+1)
    (hlq : lo≤q) (hqh : q≤hi) (hB : min (0.637^2) (1/2-lo)≤ρ^2)
    (hhalf : min (0.637^2) (1/2-lo)≤1/2)
    (hg : 0<g) (hg1 : g≤1) (hfloor : (2*g-1)^2≤1-4*hi)
    (hρ : 0≤ρ) (hr : ρ<r) (hrR : r≤R) (hRS : R≤S)
    (hH : 0≤H) (hZ : 0≤Z) (hgain : 0≤gain)
    (hplain : ordinarySq g (min (0.637^2) (1/2-lo))≤H^2)
    (hlong : longSq g (min (0.637^2) (1/2-lo))≤Z)
    (hgeom : let A := hi*H/(r-ρ); A+(ρ/r)^k*max (ρ-A) 0 ≤ D)
    (hPSD : hi*Z≤D) (hD : D≤1+lo*gain) (hSchur : Z≤gain*(1+lo*gain-D))
    (hm : ∀ i, PurePath.mass K (i+1) ≤ R^i)
    (hpower : R^k*(1+q*gain) ≤ S^((k:ℝ)+1-P)) (b : Bool) (n : ℕ) (hkn : k≤n) :
    (∀ f : V → ℝ, SegmentLower.rms (SegmentLower.applyWord K (List.replicate (n+1) b) f) ≤
      S^((n:ℝ)+1-P)*SegmentLower.rms f) ∧
    SegmentLower.rms (FiniteHost.rooted K (List.replicate (n+1) b)) ≤
      S^((n:ℝ)+1-(P+1)/2) := by
  subst q
  have hq0 : 0≤SegmentLower.degreeVariance K := SegmentLower.average_nonneg fun _ => sq_nonneg _
  have hb := support_box hlq
  have hgq : g≤lowerRatio (SegmentLower.degreeVariance K) := by
    have ht := ratio_floor hqh hfloor
    linarith only [ht]
  obtain ⟨he,hs⟩ := envelope_box hq hg hg1 hgq hb hhalf hplain hZ hlong
  obtain ⟨ha,hz,h1,hd,hdet⟩ := parameters hq0 hlq hqh hρ hr hrR hH hZ k
    hgeom hPSD hgain hD hSchur
  have hR := hr.trans_le hrR
  exact exact_rates K b k n hkn (hρ.trans hR.le) ((lt_of_le_of_lt hρ hR).trans_le hRS) hRS hpower
    (long_blocks hc hrange hq R ρ H (Real.sqrt Z) D _ k true (fun _ => hk)
      hρ hR (hb.trans hB) hH (Real.sqrt_nonneg _) he hs hm ha hz h1 hd hdet b n hkn)

#print axioms finite_box
#print axioms envelope_box
#print axioms parameters
#print axioms ordinary_box
#print axioms sliced_box
#print axioms ordinary_to_long
#print axioms scaled_schur
end
end ChenLin.LongBoxes
