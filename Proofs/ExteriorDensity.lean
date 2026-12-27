module
public import ExteriorSingularity
public import WholeChord
public import MeasurableChord
public import OvalUniform

@[expose] public section

/-! Collar splitting of the actual line filter for the exponential criterion.
The same explicit radius works at every angle. Both endpoints are assigned
to the closed projection, where the singular density is set to zero. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Wigner.Strip.Interior

/-- The radius uses a common collar of size r for the continued interiorF,
a lower width D and a positive lower chord factor m. -/
def ovalCollarRadius (m D A r : ℝ) : ℝ :=
  min (r/4) (min (D/16) ((m * √(D/2) / (9*π) / (A+1))^2 / 4))

theorem ovalCollarRadius_spec {m D A r : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r) :
    let ρ := ovalCollarRadius m D A r
    0 < ρ ∧ 4*ρ ≤ r ∧ 16*ρ ≤ D ∧ 4*ρ ≤ (m * √(D/2) / (9*π) / (A+1))^2 := by
  intro ρ
  have h₁ : ρ ≤ r/4 := min_le_left _ _
  have h₂ : ρ ≤ D/16 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ρ ≤ (m * √(D/2) / (9*π) / (A+1))^2 / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by unfold ρ ovalCollarRadius; positivity, by linarith, by linarith, by linarith⟩

def ovalGamma (K : Set ℂ) (t a b : ℝ) (g : ℂ → ℂ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (Metric.infDist x (lineProjection t '' K)) * (interiorF g a b x).re

def ovalAlpha (K : Set ℂ) (t a b : ℝ) (g : ℂ → ℂ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Metric.infDist x (lineProjection t '' K) = 0 then 0
  else exteriorBeta K t x - ovalGamma K t a b g χ x

variable {K : Set ℂ} {t a b m M D W A r ρ x : ℝ} {g : ℂ → ℂ} {χ : ℝ → ℝ}

theorem ovalAlpha_inside (hp : lineProjection t '' K = Icc a b) (hx : x ∈ Icc a b) :
    ovalAlpha K t a b g χ x = 0 := by
  rw [ovalAlpha, hp, Metric.infDist_zero_of_mem hx, ite_eq_left rfl]

private theorem projected_pos (hab : a < b) (hp : lineProjection t '' K = Icc a b)
    (hx : x ∉ Icc a b) : 0 < Metric.infDist x (lineProjection t '' K) := by
  rw [hp]
  exact (isClosed_Icc.notMem_iff_infDist_pos (nonempty_Icc.mpr hab.le)).mp hx

/-- The near-endpoint lower bound dominates the continued filter throughout
the entire exterior collar. The upper bound holds at every positive separation. -/
theorem exteriorBeta_collar (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b)
    (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r)
    (hw : D ≤ b-a ∧ b-a ≤ W)
    (hg : ∀ u : ℝ, u ∈ Icc a b → m ≤ (g u).re ∧ (g u).re ≤ M)
    (hch : chordSlice K t =ᵐ[volume]
      (Ioc a b).indicator (fun u : ℝ => 2 * (↑(√((u-a)*(b-u))) : ℂ) * g u))
    (hx : x ∉ Icc a b) :
    let v := Metric.infDist x (lineProjection t '' K)
    exteriorBeta K t x ≤ 1 + (2*M*√W/π)*(√v)⁻¹ ∧
      (v ≤ 4*ovalCollarRadius m D A r → 1 + A ≤ exteriorBeta K t x) := by
  intro v
  have hab := sub_pos.mp (hD.trans_le hw.1)
  have hv : 0 < v := projected_pos hab hp hx
  obtain ⟨hu,hl⟩ := exteriorBeta_singular hk hab hp hx hm hM hg hch
  obtain ⟨_,_,hd,hs⟩ := ovalCollarRadius_spec hm hD hA hr
  constructor
  · rw [← div_eq_mul_inv]
    apply hu.trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hw.2)
        (by positivity)) pi_pos.le) (sqrt_nonneg _))
  intro hnear
  apply le_trans _ (hl (by change 4*v ≤ b-a; linarith [hw.1]))
  apply add_le_add le_rfl
  have hs' : √v ≤ m * √(D/2) / (9*π) / (A+1) := by
    simpa only [sqrt_sq (show 0 ≤ m * √(D/2) / (9*π) / (A+1) by positivity)]
      using sqrt_le_sqrt (hnear.trans hs)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hv)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (show A ≤ A+1 by linarith) (sqrt_nonneg _)).trans
    (((le_div_iff₀ (by positivity)).mp hs').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (by linarith [hw.1])) hm.le) (by positivity)))

#print axioms ovalCollarRadius_spec
#print axioms exteriorBeta_collar

theorem ovalGamma_bound (hA : 0 ≤ A) (hρ : 3*ρ ≤ r)
    (hχ : ∀ u, χ u ∈ Icc (0:ℝ) 1) (hcut : ∀ u, 3*ρ ≤ u → χ u = 0)
    (hF : ∀ y : ℝ, Metric.infDist y (lineProjection t '' K) ≤ r → ‖interiorF g a b y‖ ≤ A)
    (x : ℝ) : |ovalGamma K t a b g χ x| ≤ A := by
  unfold ovalGamma
  by_cases hv : 3*ρ ≤ Metric.infDist x (lineProjection t '' K)
  · rw [hcut _ hv, zero_mul, abs_zero]
    exact hA
  rw [abs_mul, abs_of_nonneg (hχ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hχ _).2).trans
    ((Complex.abs_re_le_norm _).trans (hF x ((le_of_not_ge hv).trans hρ)))

/-- The cutoff may have any shape in the transition region. Every smaller
positive radius also works, with the very same constants in the envelope. -/
theorem ovalAlpha_exterior (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b)
    (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r)
    (hw : D ≤ b-a ∧ b-a ≤ W)
    (hg : ∀ u : ℝ, u ∈ Icc a b → m ≤ (g u).re ∧ (g u).re ≤ M)
    (hch : chordSlice K t =ᵐ[volume]
      (Ioc a b).indicator (fun u : ℝ => 2 * (↑(√((u-a)*(b-u))) : ℂ) * g u))
    (hF : ∀ y : ℝ, Metric.infDist y (lineProjection t '' K) ≤ r → ‖interiorF g a b y‖ ≤ A)
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D A r)
    (hχ : ∀ u, χ u ∈ Icc (0:ℝ) 1) (hcut : ∀ u, 3*ρ ≤ u → χ u = 0)
    (hx : x ∉ Icc a b) :
    let v := Metric.infDist x (lineProjection t '' K)
    1 ≤ ovalAlpha K t a b g χ x ∧
      ovalAlpha K t a b g χ x ≤ 1 + A + (2*M*√W/π)*(√v)⁻¹ := by
  intro v
  have hv : 0 < v := projected_pos (sub_pos.mp (hD.trans_le hw.1)) hp hx
  obtain ⟨hu,hl⟩ := exteriorBeta_collar hk hp hm hM hD hA hr hw hg hch hx
  have hsize := (ovalCollarRadius_spec hm hD hA hr).2.1
  have hγ := abs_le.mp (ovalGamma_bound hA (by linarith : 3*ρ ≤ r) hχ hcut hF x)
  rw [ovalAlpha, ite_eq_right hv.ne']
  constructor
  · by_cases hnear : v ≤ 4*ovalCollarRadius m D A r
    · linarith only [hl hnear, hγ.2]
    rw [ovalGamma, hcut _ (by change 3*ρ ≤ v; linarith), zero_mul, sub_zero]
    exact exteriorBeta_ge_one K t x
  · change exteriorBeta K t x ≤ 1 + (2*M*√W/π)*(√v)⁻¹ at hu
    linarith only [hu, hγ.1]

private theorem ovalDensity_response_of_ne (hab : a < b) (hp : lineProjection t '' K = Icc a b)
    (hχ : χ 0 = 1) (g : ℂ → ℂ) (hxa : x ≠ a) (hxb : x ≠ b) :
    ovalAlpha K t a b g χ x + ovalGamma K t a b g χ x =
      (lineResponse K t a b g x).re := by
  by_cases hx : x ∈ Icc a b
  · have hi : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
    rw [ovalAlpha_inside hp hx, zero_add, ovalGamma, lineResponse, ite_eq_left hi,
      hp, Metric.infDist_zero_of_mem hx, hχ, one_mul]
  · rw [ovalAlpha, ite_eq_right (projected_pos hab hp hx).ne', sub_add_cancel,
      lineResponse, ite_eq_right (fun h => hx (Ioo_subset_Icc_self h)), Complex.ofReal_re]

theorem ovalDensity_lineResponse_re (hab : a < b) (hp : lineProjection t '' K = Icc a b)
    (hχ : χ 0 = 1) (g : ℂ → ℂ) :
    (fun x => ovalAlpha K t a b g χ x + ovalGamma K t a b g χ x) =ᵐ[volume]
      fun x => (lineResponse K t a b g x).re := by
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hna, hnb] with x hxa hxb
  exact ovalDensity_response_of_ne hab hp hχ g hxa hxb

theorem ovalDensity_lineResponse {V : Set ℂ} (hV : Convex ℝ V) (ho : IsOpen V)
    (hg : AnalyticOnNhd ℂ g V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hab : a < b) (hre : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hp : lineProjection t '' K = Icc a b) (hχ : χ 0 = 1) :
    (fun x => ((ovalAlpha K t a b g χ x + ovalGamma K t a b g χ x : ℝ) : ℂ)) =ᵐ[volume]
      lineResponse K t a b g := by
  filter_upwards [ovalDensity_lineResponse_re hab hp hχ g] with x hx
  rw [hx, lineResponse]
  split_ifs with hi
  · have hmem : (x:ℂ) ∈ V :=
      real_segment_mem hV ha hb (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hi)
    simpa [interiorF_real hV ho hg ha hb hab hre hmem] using
      Complex.re_add_im (interiorF g a b x)
  · rw [Complex.ofReal_re]

#print axioms ovalGamma_bound
#print axioms ovalAlpha_exterior
#print axioms ovalDensity_lineResponse

/-- Distance on the joint angle and quadrature parameter space. -/
def ovalLineDist (K : Set ℂ) (p : ℝ × ℝ) : ℝ :=
  Metric.infDist p.2 (lineProjection p.1 '' K)

theorem ovalLineDist_continuous (hk : IsCompact K) : Continuous (ovalLineDist K) := by
  have he : ovalLineDist K =
      fun p => sInf ((fun y => dist p.2 (lineProjection p.1 y)) '' K) := by
    funext p
    rw [ovalLineDist, Metric.infDist_eq_iInf, ← sInf_image', image_image]
  rw [he]
  apply hk.continuous_sInf
  change Continuous (fun z : (ℝ × ℝ) × ℂ => dist z.1.2 (lineProjection z.1.1 z.2))
  unfold lineProjection
  fun_prop

theorem ovalLineDist_le (K : Set ℂ) (t x y : ℝ) :
    ovalLineDist K (t,y) ≤ ovalLineDist K (t,x) + |x-y| := by
  rw [← Real.dist_eq, dist_comm]
  exact Metric.infDist_le_infDist_add_dist

theorem exteriorBeta_measurable (hk : MeasurableSet K) :
    Measurable (fun p : ℝ × ℝ => exteriorBeta K p.1 p.2) := by
  have hL : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      volume.real {y | ray p.1.1 p.2 y ∈ K}) := by
    have hm := Complex.continuous_re.measurable.comp (measurable_chordSlice_joint hk).measurable
    simpa only [Function.comp_def, chordSlice_eq_length hk, Complex.ofReal_re] using hm
  have hd : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.2-p.2)^2) := by fun_prop
  exact measurable_const.add (measurable_const.mul (StronglyMeasurable.integral_prod_right
    (ν := volume) (f := fun p : ℝ × ℝ => fun u =>
      volume.real {y | ray p.1 u y ∈ K} / (p.2-u)^2)
    (by unfold Function.uncurry; exact (hL.div hd).stronglyMeasurable)).measurable)

theorem exteriorBeta_periodic (K : Set ℂ) (x : ℝ) :
    Function.Periodic (fun t => exteriorBeta K t x) (2*π) := by
  intro t
  simp only [exteriorBeta, ray, (periodic_circleMap 0 1) t]

section Family
variable {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}

def ovalFamilyGamma (K : Set ℂ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := ovalGamma K p.1 (l p.1) (u p.1) (G p.1) χ p.2

def ovalFamilyAlpha (K : Set ℂ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := ovalAlpha K p.1 (l p.1) (u p.1) (G p.1) χ p.2

theorem ovalFamilyGamma_measurable (hk : IsCompact K) (hχ : Measurable χ)
    (hcut : ∀ v, r ≤ v → χ v = 0)
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      {p | ovalLineDist K p ≤ r}) :
    Measurable (ovalFamilyGamma K l u G χ) := by
  let F := fun p : ℝ × ℝ => (interiorF (G p.1) (l p.1) (u p.1) p.2).re
  let S := {p | ovalLineDist K p ≤ r}
  have hs : MeasurableSet S :=
    measurableSet_le (ovalLineDist_continuous hk).measurable measurable_const
  have hf : ContinuousOn F S := Complex.continuous_re.comp_continuousOn hcont
  have hm : Measurable (S.indicator F) :=
    hf.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hs
  have he : ovalFamilyGamma K l u G χ =
      fun p => χ (ovalLineDist K p) * S.indicator F p := by
    funext p
    change χ (ovalLineDist K p) * F p = _
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
    · rw [hcut _ (le_of_not_ge h), zero_mul, zero_mul]
  rw [he]
  exact (hχ.comp (ovalLineDist_continuous hk).measurable).mul hm

theorem ovalFamilyAlpha_measurable (hk : IsCompact K)
    (hγ : Measurable (ovalFamilyGamma K l u G χ)) :
    Measurable (ovalFamilyAlpha K l u G χ) :=
  Measurable.ite (measurableSet_eq_fun (ovalLineDist_continuous hk).measurable
    (measurable_const (a := 0))) measurable_const
      ((exteriorBeta_measurable hk.measurableSet).sub hγ)

theorem ovalFamilyAlpha_periodic (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hw : ∀ t, l t ≤ u t) (hper : Function.Periodic G (2*π)) (χ : ℝ → ℝ) (z : ℂ) :
    Function.Periodic (fun t => ovalFamilyAlpha K l u G χ (t,lineProjection t z)) (2*π) := by
  intro t
  have ht : lineProjection (t+2*π) = lineProjection t := by
    funext w
    simp [lineProjection, cos_add_two_pi, sin_add_two_pi]
  have he : Icc (l (t+2*π)) (u (t+2*π)) = Icc (l t) (u t) := by
    rw [← hp, ← hp, ht]
  have hl := congrArg sInf he
  have hu := congrArg sSup he
  rw [csInf_Icc (hw _), csInf_Icc (hw _)] at hl
  rw [csSup_Icc (hw _), csSup_Icc (hw _)] at hu
  simp only [ovalFamilyAlpha, ovalAlpha, ovalGamma, ht, hl, hu, hper t,
    show exteriorBeta K (t+2*π) (lineProjection t z) = exteriorBeta K t (lineProjection t z)
      from exteriorBeta_periodic K _ _]

#print axioms ovalLineDist_continuous
#print axioms exteriorBeta_measurable
#print axioms ovalFamilyGamma_measurable
#print axioms ovalFamilyAlpha_periodic

private theorem lineProjection_ae_ne {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᵐ z : ℂ, ∀ᵐ t : ℝ, lineProjection t z ≠ f t := by
  have hpair : Continuous (fun p : ℝ × ℂ => lineProjection p.1 p.2) := by
    unfold lineProjection
    fun_prop
  have hm : MeasurableSet {p : ℝ × ℂ | lineProjection p.1 p.2 ≠ f p.1} :=
    (measurableSet_eq_fun hpair.measurable (hf.comp continuous_fst).measurable).compl
  apply (Measure.ae_ae_comm (p := fun t z => lineProjection t z ≠ f t) hm).mp
  filter_upwards with t
  have hl : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  have hs : MeasurableSet {z : ℂ | lineProjection t z ≠ f t} :=
    (measurableSet_eq_fun hl.measurable measurable_const).compl
  rw [← (planeChart_mp t).map_eq, ae_map_iff (planeChart t).measurable.aemeasurable hs,
    Measure.volume_eq_prod]
  simp only [planeChart_apply, lineProjection_ray]
  have he : MeasurableSet {p : ℝ × ℝ | p.1 ≠ f t} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ f t) he).mpr
  have hne : ∀ᵐ x : ℝ, x ≠ f t := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hx
  exact Eventually.of_forall fun _ => hx

/-- With the closed-projection representative the angular decomposition agrees
with the physical Abel response away from an explicit null set of incidences. -/
theorem ovalDensity_angular_ae (hk : IsCompact K)
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hw : ∀ t, l t < u t) (hχ : χ 0 = 1) (G : ℝ → ℂ → ℂ) :
    ∀ᵐ z : ℂ, ∀ᵐ t : ℝ,
      ovalFamilyAlpha K l u G χ (t,lineProjection t z) +
      ovalFamilyGamma K l u G χ (t,lineProjection t z) =
        (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re := by
  have hc : Continuous (Function.uncurry lineProjection) := by
    unfold Function.uncurry lineProjection
    fun_prop
  have hl : Continuous l := by
    have he : l = fun t => sInf (lineProjection t '' K) := by
      funext t
      rw [hp, csInf_Icc (hw t).le]
    rw [he]
    exact hk.continuous_sInf hc
  have hu : Continuous u := by
    have he : u = fun t => sSup (lineProjection t '' K) := by
      funext t
      rw [hp, csSup_Icc (hw t).le]
    rw [he]
    exact hk.continuous_sSup hc
  filter_upwards [lineProjection_ae_ne hl, lineProjection_ae_ne hu] with z hz₁ hz₂
  filter_upwards [hz₁,hz₂] with t ht₁ ht₂
  exact ovalDensity_response_of_ne (hw t) (hp t) hχ (G t) ht₁ ht₂

#print axioms ovalDensity_angular_ae

private theorem oval_angular_split {z : ℂ} {α γ f : ℝ → ℝ} {B C : ℝ}
    (hk : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : Measurable α) (hp : ∀ t, 0 ≤ α t) (hper : Function.Periodic α (2*π))
    (hs : ∀ t, 0 < ovalDist K z t → α t ≤ B + C * (√(ovalDist K z t))⁻¹)
    (hin : ∀ t, ovalDist K z t = 0 → α t = 0)
    (hγ : Measurable γ) (hb : ∀ t, |γ t| ≤ A)
    (he : ∀ᵐ t : ℝ, α t + γ t = f t) (hrad : (∫ t in (0:ℝ)..2*π, f t)/(2*π) = 1) :
    (∫ t in (0:ℝ)..2*π, α t)/(2*π) + (∫ t in (0:ℝ)..2*π, γ t)/(2*π) = 1 := by
  have hd : ovalDist K z = ovalExcess K z :=
    funext fun t => (ovalExcess_eq_dist hk hne hconv z t).symm
  rw [hd] at hs hin
  have hi := oval_density_intervalIntegrable hk hne hconv hρ hz hB hC ha hp hper hs hin 0 (2*π)
  have hc : IntervalIntegrable (fun _ : ℝ => A) volume 0 (2*π) := intervalIntegrable_const
  have hj : IntervalIntegrable γ volume 0 (2*π) := by
    apply hc.mono_fun' hγ.aestronglyMeasurable
    filter_upwards with t
    exact (Real.norm_eq_abs _).trans_le (hb _)
  have hsum : (∫ t in (0:ℝ)..2*π, α t + γ t) = ∫ t in (0:ℝ)..2*π, f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with t ht _
    exact ht
  rw [← add_div, ← intervalIntegral.integral_add hi hj, hsum, hrad]

/-- Angular exterior charge for the physical split. The Radon premise is
on lineResponse itself, before endpoint reassignment and before the cutoff.
Measurability, integrability, periodicity and the singular envelope for the
new density follow from the chord hypotheses. -/
theorem ovalDensity_uniform_charge
    (hk : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r)
    (hw : ∀ t, D ≤ u t - l t ∧ u t - l t ≤ W)
    (hg : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re ∧ (G t y).re ≤ M)
    (hch : ∀ t, chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator
      (fun y : ℝ => 2 * (↑(√((y-l t)*(u t-y))) : ℂ) * G t y))
    (hF : ∀ t, ∀ y : ℝ, Metric.infDist y (lineProjection t '' K) ≤ r →
      ‖interiorF (G t) (l t) (u t) y‖ ≤ A)
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      {p | ovalLineDist K p ≤ r}) (hper : Function.Periodic G (2*π))
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D A r)
    (hmχ : Measurable χ) (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : χ 0 = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0)
    (hrad : ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re) /
        (2*π) = 1)
    {ψ : ℝ → ℝ} (hmψ : Measurable ψ) (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1)
    (hψ' : ∀ v, 2 ≤ v → ψ v = 1) :
    ∃ η : ℝ, 0 < η ∧ η < ρ/4 ∧ ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, ψ (ovalDist K z t / η) *
        (ovalFamilyAlpha K l u G χ (t,lineProjection t z) - 1/4)) / (2*π) +
      (∫ t in (0:ℝ)..2*π, ovalFamilyGamma K l u G χ (t,lineProjection t z)) / (2*π) ≥ 1/2 := by
  have hsize := (ovalCollarRadius_spec hm hD hA hr).2.1
  have h3 : 3*ρ ≤ r := by linarith
  have hγ := ovalFamilyGamma_measurable hk hmχ (fun v hv => hcut v (h3.trans hv)) hcont
  have hα := ovalFamilyAlpha_measurable hk hγ
  have hab (t : ℝ) := sub_pos.mp (hD.trans_le (hw t).1)
  have he := ovalDensity_angular_ae hk hp hab hone G
  have hB : 0 ≤ 1+A := by positivity
  have hC : 0 ≤ 2*M*√W/π := by positivity
  apply oval_uniform_charge (α := fun t y => ovalFamilyAlpha K l u G χ (t,y))
    (b := fun z => (∫ t in (0:ℝ)..2*π, ovalFamilyGamma K l u G χ (t,lineProjection t z)) / (2*π))
    hk hne hconv hρ hB hC hmψ hψ hψ'
  filter_upwards [hrad,he] with z hz hez
  intro hd
  let α := fun t => ovalFamilyAlpha K l u G χ (t,lineProjection t z)
  let γ := fun t => ovalFamilyGamma K l u G χ (t,lineProjection t z)
  have hc : Continuous (fun t => (t,lineProjection t z)) := by unfold lineProjection; fun_prop
  have ha : Measurable α := hα.comp hc.measurable
  have hγm : Measurable γ := hγ.comp hc.measurable
  have hγb (t : ℝ) : |γ t| ≤ A := ovalGamma_bound hA h3 hχ hcut (hF t) _
  have hp' := ovalFamilyAlpha_periodic hp (fun t => (hab t).le) hper χ z
  have hbound (t : ℝ) (ht : 0 < ovalDist K z t) :
      1 ≤ α t ∧ α t ≤ 1+A+(2*M*√W/π)*(√(ovalDist K z t))⁻¹ := by
    apply ovalAlpha_exterior hk (hp t) hm hM hD hA hr (hw t) (hg t) (hch t) (hF t)
      hρ hsmall hχ hcut
    intro hmem
    exact ht.ne' (Metric.infDist_zero_of_mem (by rw [hp]; exact hmem))
  have hin (t : ℝ) (ht : ovalDist K z t = 0) : α t = 0 := ite_eq_left ht
  have hpos (t : ℝ) : 0 ≤ α t := by
    rcases (show 0 ≤ ovalDist K z t from Metric.infDist_nonneg).eq_or_lt with ht | ht
    · exact (hin t ht.symm).ge
    · exact zero_le_one.trans (hbound t ht).1
  have hs := fun t ht => (hbound t ht).2
  exact ⟨ha,hpos,hp',hs,hin,oval_angular_split hk hne hconv hρ hd hB hC ha hpos hp' hs hin
    hγm hγb hez (hz hd)⟩

#print axioms ovalDensity_uniform_charge

/-- Trimmed symbol in the joint coordinates of the exterior quadrature estimate. -/
def ovalTrimSymbol (K : Set ℂ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ)
    (χ ψ : ℝ → ℝ) (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  ψ (ovalLineDist K p / η) * (ovalFamilyAlpha K l u G χ p - 1/4)

theorem ovalTrimSymbol_measurable (hk : IsCompact K)
    (hγ : Measurable (ovalFamilyGamma K l u G χ))
    {ψ : ℝ → ℝ} (hmψ : Measurable ψ) (η : ℝ) :
    Measurable (ovalTrimSymbol K l u G χ ψ η) :=
  (hmψ.comp ((ovalLineDist_continuous hk).measurable.div_const η)).mul
    ((ovalFamilyAlpha_measurable hk hγ).sub measurable_const)

theorem ovalTrimSymbol_bounds
    (hk : IsCompact K) (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r)
    (hw : ∀ t, D ≤ u t - l t ∧ u t - l t ≤ W)
    (hg : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re ∧ (G t y).re ≤ M)
    (hch : ∀ t, chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator
      (fun y : ℝ => 2 * (↑(√((y-l t)*(u t-y))) : ℂ) * G t y))
    (hF : ∀ t, ∀ y : ℝ, Metric.infDist y (lineProjection t '' K) ≤ r →
      ‖interiorF (G t) (l t) (u t) y‖ ≤ A)
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D A r)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, 3*ρ ≤ v → χ v = 0)
    {ψ : ℝ → ℝ} (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1)
    (hz : ∀ v, v ≤ 1 → ψ v = 0) {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    let α := ovalFamilyAlpha K l u G χ p
    let v := ovalLineDist K p
    let j := ovalTrimSymbol K l u G χ ψ η p
    0 ≤ α ∧ 0 ≤ j ∧ |j| ≤ 1+A+(2*M*√W/π)*(√η)⁻¹ ∧
      (v ≤ η → j = 0) ∧ (0 < v → j + 1/4 ≤ α) := by
  intro α v j
  have hj : j = ψ (v / η) * (α - 1/4) := rfl
  have hzero (hle : v ≤ η) : j = 0 := by
    rw [hj, hz _ ((div_le_one hη).mpr hle), zero_mul]
  have hbound : 0 ≤ 1+A+(2*M*√W/π)*(√η)⁻¹ := by positivity
  rcases (show 0 ≤ v from Metric.infDist_nonneg).eq_or_lt with hv | hv
  · have hα : α = 0 := ite_eq_left hv.symm
    have hj0 := hzero (hv.ge.trans hη.le)
    exact ⟨hα.ge,hj0.ge,by rw [hj0,abs_zero]; exact hbound,hzero,
      fun h => False.elim (h.ne hv)⟩
  have he : p.2 ∉ Icc (l p.1) (u p.1) := by
    intro hmem
    exact hv.ne' (Metric.infDist_zero_of_mem (by rw [hp]; exact hmem))
  have hα : 1 ≤ α ∧ α ≤ 1+A+(2*M*√W/π)*(√v)⁻¹ :=
    ovalAlpha_exterior hk (hp p.1) hm hM hD hA hr (hw p.1) (hg p.1) (hch p.1) (hF p.1)
      hρ hsmall hχ hcut he
  have hsub : 0 ≤ α-1/4 := by linarith [hα.1]
  have hj0 : 0 ≤ j := (mul_nonneg (hψ _).1 hsub).trans hj.ge
  have hjle : j ≤ α-1/4 := hj.trans_le (mul_le_of_le_one_left hsub (hψ _).2)
  refine ⟨zero_le_one.trans hα.1,hj0,?_,hzero,fun _ => by linarith only [hjle]⟩
  rw [abs_of_nonneg hj0]
  rcases le_or_gt v η with h | h
  · exact (hzero h).trans_le hbound
  apply (hjle.trans (sub_le_self _ (by norm_num))).trans
  exact hα.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (inv_anti₀ (sqrt_pos.mpr hη) (sqrt_le_sqrt h.le)) (by positivity)))

#print axioms ovalTrimSymbol_measurable
#print axioms ovalTrimSymbol_bounds
end Family

end Wigner.Fock
