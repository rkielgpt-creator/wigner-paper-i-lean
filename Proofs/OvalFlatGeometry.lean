module
public import OvalAffineCovariance

@[expose] public section

/-! A symplectic blow-up at a finite-order graph point. The conclusion is
convergence of actual localized integrals for every integrable test on the plane. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped Pointwise

/-- The reciprocal horizontal scale in the original body. -/
def flatScale (k : ℕ) (T : ℝ) : ℝ := (T^2) ^ ((↑(k+1) : ℝ)⁻¹)

/-- The pullback of T • K in the symplectically rescaled tangent chart. -/
def flatPull (K : Set ℂ) (w : ℂ) (t : ℝ) (k : ℕ) (T : ℝ) : Set ℂ :=
  (affinePhase (T • w) t (T / flatScale k T)) ⁻¹' (T • K)

theorem flatScale_pos (k : ℕ) {T : ℝ} (hT : 0 < T) : 0 < flatScale k T :=
  Real.rpow_pos_of_pos (by positivity) _

theorem flatScale_tendsto (k : ℕ) : Tendsto (flatScale k) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < (↑(k+1) : ℝ)⁻¹)).comp
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

theorem flatPull_mem (K : Set ℂ) (w : ℂ) (t : ℝ) (k : ℕ) {T : ℝ} (hT : 0 < T)
    (z : ℂ) : z ∈ flatPull K w t k T ↔
      w + planeRotation t ⟨z.re / flatScale k T, z.im / flatScale k T ^ k⟩ ∈ K := by
  let r := flatScale k T
  have hr := flatScale_pos k hT
  have hp : r^k * r = T^2 := by
    rw [← pow_succ]
    exact Real.rpow_inv_natCast_pow (sq_nonneg T) (Nat.succ_ne_zero _)
  have he : phaseSqueeze (T/r) z = T • (⟨z.re/r,z.im/r^k⟩ : ℂ) := by
    have hr' : 0 < r := hr
    apply Complex.ext
    · rw [Complex.smul_re, smul_eq_mul]
      change T/r * z.re = T * (z.re/r)
      ring
    · rw [Complex.smul_im, smul_eq_mul]
      change (T/r)⁻¹ * z.im = T * (z.im/r^k)
      rw [inv_div]
      field_simp
      linear_combination z.im * hp
  change T • w + planeRotation t (phaseSqueeze (T/r) z) ∈ T • K ↔ _
  rw [he,map_smul,← smul_add,smul_mem_smul_set_iff₀ hT.ne']

/-- A graph has zero planar area. -/
theorem ae_off_graph {F : ℝ → ℝ} (hF : Measurable F) :
    ∀ᵐ z : ℂ, z.im ≠ F z.re := by
  have he : ∀ᵐ y : ℝ × ℝ, y.2 ≠ F y.1 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)).compl
    filter_upwards with x
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact measure_singleton (F x)
  have hv := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae
    (p := fun y => y.2 ≠ F y.1) he
  simpa only [Complex.measurableEquivRealProd_apply] using hv

variable {K : Set ℂ} {w : ℂ} {t : ℝ} {k : ℕ} {g : ℝ → ℝ}

/-- Local lower boundary q^k g(q), with the normal chosen toward the body.
Continuity at zero suffices, including for nonanalytic contacts. -/
def HasContactGraph (K : Set ℂ) (w : ℂ) (t : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop :=
  ContinuousAt g 0 ∧
  ∀ᶠ z : ℂ in 𝓝 0, w + planeRotation t z ∈ K ↔ g z.re * z.re^k ≤ z.im

theorem flatPull_eventually (hk : k ≠ 0) (hg : HasContactGraph K w t k g)
    (z : ℂ) (hz : z.im ≠ g 0 * z.re^k) :
    ∀ᶠ T : ℝ in atTop, z ∈ flatPull K w t k T ↔ g 0 * z.re^k ≤ z.im := by
  have hq := (flatScale_tendsto k).const_div_atTop z.re
  have hp := ((tendsto_pow_atTop hk).comp (flatScale_tendsto k)).const_div_atTop z.im
  have hsmall : Tendsto (fun T : ℝ =>
      (⟨z.re / flatScale k T, z.im / flatScale k T ^ k⟩ : ℂ)) atTop (𝓝 0) := by
    have hv := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
      (hq.prodMk_nhds hp)
    exact hv
  have ha : Tendsto (fun T => g (z.re / flatScale k T) * z.re^k) atTop (𝓝 (g 0 * z.re^k)) :=
    (hg.1.tendsto.comp hq).mul_const _
  have he : ∀ᶠ T : ℝ in atTop, g (z.re / flatScale k T) * z.re^k ≤ z.im ↔
      g 0 * z.re^k ≤ z.im := by
    rcases lt_or_gt_of_ne hz with h|h
    · filter_upwards [ha.eventually (lt_mem_nhds h)] with T hT
      exact iff_of_false (not_le.mpr hT) (not_le.mpr h)
    · filter_upwards [ha.eventually (gt_mem_nhds h)] with T hT
      exact iff_of_true (le_of_lt hT) h.le
  filter_upwards [eventually_gt_atTop 0,hsmall.eventually hg.2,he] with T hT hchart hlimit
  rw [flatPull_mem K w t k hT,hchart]
  rw [div_pow,← mul_div_assoc,div_le_div_iff_of_pos_right (pow_pos (flatScale_pos k hT) k)]
  exact hlimit

theorem flatPull_integral (hc : IsCompact K) (hk : k ≠ 0)
    (hg : HasContactGraph K w t k g) {F : ℂ → ℂ} (hF : Integrable F) :
    Tendsto (fun T : ℝ => ∫ z in flatPull K w t k T, F z) atTop
      (𝓝 (∫ z in {z : ℂ | g 0 * z.re^k ≤ z.im}, F z)) := by
  let E := {z : ℂ | g 0 * z.re^k ≤ z.im}
  have hm : ∀ᶠ T : ℝ in atTop, MeasurableSet (flatPull K w t k T) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (affinePhase_preserving (div_pos hT (flatScale_pos k hT)) _ _).measurable
      (hc.smul T).measurableSet
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) Complex.continuous_im.measurable
  have hlim : ∀ᵐ z : ℂ, Tendsto (fun T => (flatPull K w t k T).indicator F z) atTop
      (𝓝 (E.indicator F z)) := by
    filter_upwards [ae_off_graph (F := fun x => g 0 * x^k) (by fun_prop)] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [flatPull_eventually hk hg z hz] with T hT
    by_cases hz' : z ∈ E
    · exact (indicator_of_mem hz' F).trans (indicator_of_mem (hT.mpr hz') F).symm
    · exact (indicator_of_notMem hz' F).trans (indicator_of_notMem (mt hT.mp hz') F).symm
  have hd := tendsto_integral_filter_of_dominated_convergence
    (F := fun T => (flatPull K w t k T).indicator F) (f := E.indicator F)
    (fun z => ‖F z‖) (hm.mono fun _ h => (hF.indicator h).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall (norm_indicator_le_norm_self F))
    hF.norm hlim
  rw [integral_indicator hE] at hd
  exact hd.congr' (hm.mono fun _ h => integral_indicator h)

#print axioms flatPull_mem
#print axioms flatPull_eventually
#print axioms flatPull_integral
end Wigner.Oval
