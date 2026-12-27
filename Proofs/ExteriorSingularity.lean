module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ExteriorChord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Quantitative exterior density of the actual line filter. The square-root
chord factor gives both the global upper estimate and a near-endpoint lower
estimate. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter
open scoped Interval

private theorem invSqrt_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => -2 * (√y)⁻¹) ((√x)⁻¹ / x) x := by
  have h := ((Real.hasDerivAt_sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne').const_mul (-2)
  convert h using 1
  field_simp [Real.sqrt_pos.mpr hx |>.ne', hx.ne']
  rw [Real.sq_sqrt hx.le]

private theorem integral_invSqrt_div {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    (∫ u in v..w, (√u)⁻¹ / u) ≤ 2 / √v := by
  have hc : ContinuousOn (fun y : ℝ => -2 * (√y)⁻¹) (Icc v w) := by
    exact continuousOn_const.mul (continuous_sqrt.continuousOn (s := Icc v w) |>.inv₀
      fun y hy => (Real.sqrt_pos.mpr (hv.trans_le hy.1)).ne')
  have hi : IntervalIntegrable (fun y : ℝ => (√y)⁻¹ / y) volume v w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hvw]
    exact (continuous_sqrt.continuousOn (s := Icc v w) |>.inv₀
      fun y hy => (Real.sqrt_pos.mpr (hv.trans_le hy.1)).ne').div
      continuousOn_id (fun y hy => (hv.trans_le hy.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvw hc
    (fun y hy => invSqrt_deriv (hv.trans hy.1)) hi]
  have := Real.sqrt_nonneg w
  have := inv_nonneg.mpr (Real.sqrt_nonneg w)
  rw [div_eq_mul_inv]
  linarith

private lemma sqrt_over_sq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    √t / (v+t)^2 ≤ (√(v+t))⁻¹ / (v+t) := by
  have hp : 0 < v+t := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have he : (√(v+t))⁻¹ / (v+t) = √(v+t) / (v+t)^2 := by
    field_simp [hp.ne', hs.ne']
    rw [Real.sq_sqrt hp.le]
  rw [he]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (sq_nonneg _)

private theorem integral_ext_upper {a b x C : ℝ} (hab : a ≤ b) (hx : b < x ∨ x < a)
    (hC : 0 ≤ C) {L : ℝ → ℝ}
    (hL : IntervalIntegrable (fun u => L u / (x-u)^2) volume a b)
    (hlen : ∀ᵐ u : ℝ, u ∈ Icc a b →
      L u ≤ C * √|x-u|) :
    (∫ u in a..b, L u / (x-u)^2) ≤
      2*C / √(if b < x then x-b else a-x) := by
  let F := fun y : ℝ => (√y)⁻¹ / y
  have he (u : ℝ) (hu : u ∈ Icc a b) : 0 < |x-u| := by
    rcases hx with hx | hx
    · exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (hu.2.trans_lt hx)))
    · exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (hx.trans_le hu.1)))
  have hcont : ContinuousOn (fun u : ℝ => C * F |x-u|) [[a,b]] := by
    rw [uIcc_of_le hab]
    have hc : Continuous (fun u : ℝ => |x-u|) := by fun_prop
    exact continuousOn_const.mul (((continuous_sqrt.comp hc).continuousOn.inv₀
      (fun u hu => (Real.sqrt_pos.mpr (he u hu)).ne')).div
      hc.continuousOn (fun u hu => (he u hu).ne'))
  have hm := intervalIntegral.integral_mono_ae_restrict hab hL hcont.intervalIntegrable (by
    change ∀ᵐ u ∂volume.restrict (Icc a b), L u / (x-u)^2 ≤ C * F |x-u|
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlen] with u hu hmem
    have hhu := hmem
    have hp := he u hhu
    have hs := Real.sqrt_pos.mpr hp
    have hh : √|x-u| / (x-u)^2 = F |x-u| := by
      unfold F
      rw [← sq_abs (x-u)]
      field_simp [hp.ne', hs.ne']
      rw [Real.sq_sqrt hp.le]
    rw [← hh, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hu hhu) (sq_nonneg _))
  refine hm.trans ?_
  rw [intervalIntegral.integral_const_mul]
  rcases hx with hx | hx
  · rw [ite_eq_left hx]
    have hEq : (∫ u in a..b, F |x-u|) = ∫ u in (x-b)..(x-a), F u := by
      rw [← intervalIntegral.integral_comp_sub_left F x]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hab] at hu
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr (hu.2.trans hx.le))]
    rw [hEq]
    convert mul_le_mul_of_nonneg_left (integral_invSqrt_div (sub_pos.mpr hx)
      (sub_le_sub_left hab x)) hC using 1; ring
  · rw [ite_eq_right (not_lt.mpr (hx.le.trans hab))]
    have hEq : (∫ u in a..b, F |x-u|) = ∫ u in (a-x)..(b-x), F u := by
      rw [← intervalIntegral.integral_comp_sub_right F x]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hab] at hu
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr (hx.le.trans hu.1)), neg_sub]
    rw [hEq]
    convert mul_le_mul_of_nonneg_left (integral_invSqrt_div (sub_pos.mpr hx)
      (sub_le_sub_right hab x)) hC using 1; ring

/-- The actual complementary filter has a global square-root envelope
on either exterior half-line as soon as the physical chord has bounded
square-root factor. No holomorphic extension is needed for this estimate. -/
theorem exteriorBeta_upper {K : Set ℂ} (hk : IsCompact K) {t a b x M : ℝ}
    (hab : a < b) (hp : lineProjection t '' K ⊆ Icc a b)
    (hx : b < x ∨ x < a) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc a b, g u ≤ M)
    (hch : (fun u : ℝ => volume.real {p | ray t u p ∈ K}) =ᵐ[volume]
      (Ioc a b).indicator (fun u => 2 * √((u-a)*(b-u)) * g u)) :
    exteriorBeta K t x ≤ 1 + (2*M*√(b-a)/π) /
      √(if b < x then x-b else a-x) := by
  let L := fun u : ℝ => volume.real {p | ray t u p ∈ K}
  have hxo : x ∉ lineProjection t '' K := fun h => by
    rcases hx with hx | hx
    · exact (not_le.mpr hx) (hp h).2
    · exact (not_le.mpr hx) (hp h).1
  have hi := exterior_chord_integrable hk hxo
  have hrepr : (∫ u, L u / (x-u)^2) = ∫ u in a..b, L u / (x-u)^2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [hch] with u hu
    by_cases hmem : u ∈ Ioc a b
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      change L u = _ at hu
      rw [indicator_of_notMem hmem] at hu
      simp [hu]
  have hlen : ∀ᵐ u : ℝ, u ∈ Icc a b →
      L u ≤ (2*M*√(b-a)) * √|x-u| := by
    filter_upwards [hch] with u hu hmem
    change L u = _ at hu
    by_cases hmu : u ∈ Ioc a b
    · rw [indicator_of_mem hmu] at hu
      rw [hu]
      have hprod : (u-a)*(b-u) ≤ (b-a)*|x-u| := by
        rcases hx with hx | hx
        · rw [abs_of_nonneg (by linarith [hmem.2])]
          exact mul_le_mul (by linarith [hmem.2]) (by linarith)
            (sub_nonneg.mpr hmem.2) (sub_nonneg.mpr hab.le)
        · rw [abs_of_nonpos (by linarith [hmem.1]), neg_sub, mul_comm (u-a)]
          exact mul_le_mul (by linarith [hmem.1]) (by linarith)
            (sub_nonneg.mpr hmem.1) (sub_nonneg.mpr hab.le)
      have hsq := Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_mul (sub_nonneg.mpr hab.le)] at hsq
      calc
        _ ≤ 2 * √((u-a)*(b-u)) * M :=
          mul_le_mul_of_nonneg_left (hg u hmem) (by positivity)
        _ ≤ 2 * (√(b-a) * √|x-u|) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hM
        _ = _ := by ring
    · rw [indicator_of_notMem hmu] at hu
      rw [hu]
      positivity
  have hbound := integral_ext_upper hab.le hx (by positivity : 0 ≤ 2*M*√(b-a))
    hi.intervalIntegrable hlen
  unfold exteriorBeta
  change 1 + (2*π)⁻¹ * (∫ u, L u / (x-u)^2) ≤ _
  rw [hrepr]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_)
  ring

#print axioms exteriorBeta_upper

/-- Near-endpoint lower bound on the physical exterior density. -/
theorem exteriorBeta_lower {K : Set ℂ} (hk : IsCompact K) {t a b x m : ℝ}
    (hab : a < b) (hp : lineProjection t '' K ⊆ Icc a b)
    (hx : b < x ∨ x < a) (hm : 0 < m) {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc a b, m ≤ g u)
    (hch : (fun u : ℝ => volume.real {p | ray t u p ∈ K}) =ᵐ[volume]
      (Ioc a b).indicator (fun u => 2 * √((u-a)*(b-u)) * g u))
    (hnear : 4 * (if b < x then x-b else a-x) ≤ b-a) :
    1 + (m * √((b-a)/2)/(9*π)) / √(if b < x then x-b else a-x) ≤
      exteriorBeta K t x := by
  let v := if b < x then x-b else a-x
  let l := if b < x then b-2*v else a+v
  let r := l+v
  let L := fun u : ℝ => volume.real {p | ray t u p ∈ K}
  change 4*v ≤ b-a at hnear
  have hv : 0 < v := by
    rcases hx with hx | hx
    · simp [v, hx]
    · unfold v
      rw [ite_eq_right (not_lt.mpr (hx.le.trans hab.le))]
      exact sub_pos.mpr hx
  have hlr : l ≤ r := by unfold r; linarith
  have hbounds (u : ℝ) (hu : u ∈ Icc l r) :
      u ∈ Ioc a b ∧ v * ((b-a)/2) ≤ (u-a)*(b-u) ∧ |x-u| ≤ 3*v := by
    rcases hx with hx | hx
    · have hv' : v = x-b := by simp [v,hx]
      have hl : l = b-2*v := by simp [l,hx]
      have hr : r = b-v := by unfold r; rw [hl]; ring
      rw [hl,hr] at hu
      have h1 : (b-a)/2 ≤ u-a := by linarith [hu.1]
      have h2 : v ≤ b-u := by linarith [hu.2]
      refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
      · rw [mul_comm v]
        exact mul_le_mul h1 h2 hv.le (by linarith)
      · rw [abs_of_nonneg (by linarith [hu.2])]
        linarith [hu.1]
    · have hn : ¬ b < x := not_lt.mpr (hx.le.trans hab.le)
      have hv' : v = a-x := by simp [v,hn]
      have hl : l = a+v := by simp [l,hn]
      have hr : r = a+2*v := by unfold r; rw [hl]; ring
      rw [hl,hr] at hu
      have h1 : v ≤ u-a := by linarith [hu.1]
      have h2 : (b-a)/2 ≤ b-u := by linarith [hu.2]
      refine ⟨⟨by linarith,by linarith⟩,mul_le_mul h1 h2 (by linarith) (by linarith),?_⟩
      rw [abs_of_nonpos (by linarith [hu.1]), neg_sub]
      linarith [hu.2]
  have hxo : x ∉ lineProjection t '' K := fun h => by
    rcases hx with hx | hx
    · exact (not_le.mpr hx) (hp h).2
    · exact (not_le.mpr hx) (hp h).1
  have hi := exterior_chord_integrable hk hxo
  let c := 2*m*√(v*((b-a)/2))/(3*v)^2
  have hnon (u : ℝ) : 0 ≤ L u / (x-u)^2 :=
    div_nonneg measureReal_nonneg (sq_nonneg _)
  have hcmp : (∫ u in l..r, c) ≤ ∫ u in l..r, L u / (x-u)^2 := by
    apply intervalIntegral.integral_mono_ae_restrict hlr intervalIntegrable_const hi.intervalIntegrable
    change ∀ᵐ u ∂volume.restrict (Icc l r), c ≤ L u / (x-u)^2
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hch] with u hu hmem
    obtain ⟨hmu,hp',hd⟩ := hbounds u hmem
    change L u = _ at hu
    rw [indicator_of_mem hmu] at hu
    have hpos : 0 < (x-u)^2 := by
      rcases hx with hx | hx
      · exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt (hmu.2.trans_lt hx)))
      · exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt (hx.trans hmu.1)))
    have hsq : (x-u)^2 ≤ (3*v)^2 := by
      rw [← sq_abs (x-u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hle : 2*m*√(v*((b-a)/2)) ≤ L u := by
      rw [hu]
      calc
        _ = 2*√(v*((b-a)/2))*m := by ring
        _ ≤ 2*√((u-a)*(b-u))*m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hp') (by norm_num)) hm.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hg u (Ioc_subset_Icc_self hmu)) (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) hpos hsq).trans
      (div_le_div_of_nonneg_right hle hpos.le)
  have htotal : (∫ u in l..r, L u / (x-u)^2) ≤ ∫ u, L u / (x-u)^2 := by
    rw [intervalIntegral.integral_of_le hlr]
    exact setIntegral_le_integral hi (Eventually.of_forall hnon)
  have hcv : (∫ u in l..r, c) = 2*m*√((b-a)/2)/(9*√v) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show r-l = v by unfold r; ring]
    unfold c
    rw [Real.sqrt_mul hv.le]
    field_simp [hv.ne', (Real.sqrt_pos.mpr hv).ne']
    rw [Real.sq_sqrt hv.le]
    ring
  rw [hcv] at hcmp
  have hh := mul_le_mul_of_nonneg_left (hcmp.trans htotal) (show 0 ≤ (2*π)⁻¹ by positivity)
  unfold exteriorBeta
  refine add_le_add le_rfl ?_
  change m * √((b-a)/2)/(9*π)/√v ≤ _
  convert hh using 1; ring

#print axioms exteriorBeta_lower

/-- Physical chord formula in the complex form used by the Radon charts. -/
theorem exteriorBeta_singular {K : Set ℂ} (hk : IsCompact K) {t a b x m M : ℝ}
    (hab : a < b) (hp : lineProjection t '' K = Icc a b)
    (hx : x ∉ Icc a b) (hm : 0 < m) (hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : ∀ u : ℝ, u ∈ Icc a b → m ≤ (g u).re ∧ (g u).re ≤ M)
    (hch : chordSlice K t =ᵐ[volume]
      (Ioc a b).indicator (fun u : ℝ => 2 * (↑(√((u-a)*(b-u))) : ℂ) * g u)) :
    let v := Metric.infDist x (lineProjection t '' K)
    exteriorBeta K t x ≤ 1 + (2*M*√(b-a)/π)/√v ∧
      (4*v ≤ b-a → 1 + (m*√((b-a)/2)/(9*π))/√v ≤ exteriorBeta K t x) := by
  intro v
  have hx' : b < x ∨ x < a := by
    by_contra! hn
    exact hx ⟨hn.2,hn.1⟩
  have hch' : (fun u : ℝ => volume.real {p | ray t u p ∈ K}) =ᵐ[volume]
      (Ioc a b).indicator (fun u => 2 * √((u-a)*(b-u)) * (g u).re) := by
    filter_upwards [hch] with u hu
    rw [chordSlice_eq_length hk.measurableSet] at hu
    have he := congrArg Complex.re hu
    by_cases hμ : u ∈ Ioc a b
    · rw [indicator_of_mem hμ] at he ⊢
      simpa [Complex.mul_re, Complex.mul_im,
        ] using he
    · rw [indicator_of_notMem hμ] at he ⊢
      exact he
  have hv : v = if b < x then x-b else a-x := by
    unfold v
    rw [hp]
    have hn : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
    rcases hx' with h | h
    · rw [ite_eq_left h]
      apply le_antisymm
      · simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr h)] using
          Metric.infDist_le_dist_of_mem (x := x) (right_mem_Icc.mpr hab.le)
      · apply (Metric.le_infDist hn).mpr
        intro y hy
        rw [Real.dist_eq,abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.2]
    · rw [ite_eq_right (not_lt.mpr (h.le.trans hab.le))]
      apply le_antisymm
      · simpa [Real.dist_eq, abs_of_neg (sub_neg.mpr h),neg_sub] using
          Metric.infDist_le_dist_of_mem (x := x) (left_mem_Icc.mpr hab.le)
      · apply (Metric.le_infDist hn).mpr
        intro y hy
        rw [Real.dist_eq,abs_of_nonpos (by linarith [hy.1])]
        linarith [hy.1]
  rw [hv]
  exact ⟨exteriorBeta_upper hk hab hp.subset hx' hM (fun u hu => (hg u hu).2) hch',
    exteriorBeta_lower hk hab hp.subset hx' hm (fun u hu => (hg u hu).1) hch'⟩

#print axioms exteriorBeta_singular

end Wigner.Fock
