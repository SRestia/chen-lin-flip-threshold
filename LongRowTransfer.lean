import LongBoxRow
import LongBoxRates
import LongChannelBoxes

/-! Each verified rational row implies the long-segment estimate for
all finite hosts whose variance lies in the closed interval of that row. -/
namespace ChenLin.LongRowTransfer
open ChenLin.FiniteHost ChenLin.FiniteMode ChenLin.SegmentLower ChenLin.PurePath
open ChenLin.GeometricMajorant ChenLin.LongBoxRates ChenLin.ShortGram
open ChenLin.LongBoxTable ChenLin.LongBoxes
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem row_bound (r : Entry ℝ) (v : Bounds r) {K : Kernel V}
    (hc : ∀ i j, K i j+K j i=2) (hr : ∀ i j, K i j∈Set.Icc 0 2)
    (hq : degreeVariance K ∈ Set.Icc r.lo r.hi)
    (b : Bool) (n : ℕ) (hn : r.first ≤ n+1) (f : V → ℝ) :
    rms (applyWord K (List.replicate (n+1) b) f) ≤
      rate (degreeVariance K)^((n:ℝ)+1-P)*rms f := by
  let q := degreeVariance K
  let k := r.first-1
  let R := if r.near then 1-c*q else 1-r.c*q
  have hf := v.first_ge
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hk1 : k+1 = r.first := by dsimp [k]; omega
  have hkR : (k:ℝ)+1 = (r.first:ℝ) := by exact_mod_cast hk1
  have hq0 : 0≤q := v.lo_nonneg.trans hq.1
  have hhi : r.hi ≤ 0.23 := by norm_num at *; exact v.hi_le
  have hqmax : q ≤ 1/4 := by have ht : q ≤ r.hi := hq.2; linarith
  have hB : supportBound q ≤ r.B := by
    unfold supportBound Entry.B
    apply min_le_min
    · norm_num; linarith [ShortGram.a_bounds.2]
    · linarith only [hq.1]
  have hγ : r.gamma ≤ r.E+r.E^2*r.lo/2 := le_rfl
  have bw : 0.712-r.lo/5 = r.w := by norm_num [Entry.w]
  have br : min (0.637^2) (1/2-r.lo) = r.B := by norm_num [Entry.B]
  have hrate : (∀ i, mass K (i+1) ≤ R^i) ∧
      r.Rlo ≤ R ∧ R≤rate q ∧ R^k*(1+q*r.gamma)≤(rate q)^((k:ℝ)+1-P) := by
    cases hcase : r.near with
    | false =>
      have hpow := medium_cut (q := q) (e := r.E) (γ := r.gamma) v.lo_nonneg hq hhi hk
        v.c_le_one (bw.trans_le (v.w_le_c hcase)) v.E_pos.le
        (by rw [hkR,bw]; norm_num [Entry.E,hcase,plow]) hγ
      simp only [R,hcase,Bool.false_eq_true,if_false]
      refine ⟨cubic_box_rate hc hr v.lo_nonneg hq hhi ⟨v.c_nonneg,v.c_le_one⟩ hB
        v.poly_bracket (v.ordinary_rate hcase),?_,hpow.2.1,?_⟩
      · simp only [Entry.Rlo,Entry.chi,hcase,Bool.false_eq_true,if_false]
        linarith only [mul_le_mul_of_nonneg_left hq.2 v.c_nonneg]
      · simpa only [mul_comm q r.gamma] using hpow.2.2
    | true =>
      have hpow := near_cut (q := q) (lo := r.lo) (e := r.E) (γ := r.gamma) v.lo_nonneg
        hq.1 (hq.2.trans hhi) hk v.E_pos.le
        (by norm_num [Entry.E,hcase,v.near_c hcase,plow]) hγ
      simp only [R,hcase,if_true]
      refine ⟨linear_rate_means hc hr hqmax,?_,hpow.2.1,?_⟩
      · simp only [Entry.Rlo,Entry.chi,hcase,if_true]
        have h := mul_le_mul_of_nonneg_right constants.2.1.le hq0
        have h' := mul_le_mul_of_nonneg_left hq.2 (by norm_num : (0:ℝ) ≤ 0.712)
        norm_num at *; linarith only [h,h']
      · simpa only [mul_comm q r.gamma] using hpow.2.2
  have hd : r.Dtop+(r.rho/r.Rlo)^k*max (r.rho-r.Dtop) 0 ≤ r.D := by
    rw [max_comm (r.rho-r.Dtop) 0]
    exact le_max_left _ _
  have hp : r.hi*r.Jsq≤r.D := le_max_right _ _
  have ht := finite_box hc hr q rfl hqmax r.lo r.hi R r.Rlo (rate q) P
    r.rho r.H r.g0 r.Jsq r.D r.gamma k (by omega)
    hq.1 hq.2 (br.trans_le v.B_rho) (br.trans_le v.B_half) v.gpos v.g_le_one v.g_square v.rho_nonneg
    v.rho_lt_Rlo hrate.2.1 hrate.2.2.1 v.H_nonneg v.Jsq_nonneg v.gamma_nonneg
    (by rw [br]; exact v.Hsq_le) (by rw [br]; exact le_rfl) hd hp v.D_le v.gain hrate.1 hrate.2.2.2 b n (by omega)
  exact ht.1 f

#print axioms row_bound
end
end ChenLin.LongRowTransfer
