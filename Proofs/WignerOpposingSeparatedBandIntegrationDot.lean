module
public import WignerOpposingSeparatedFixedPairDot
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Actual finite at-once integration after the six full detuning
integrations. The compact box is only a domain of integration; no
absolute value is applied in z or in the radial energies before the
Fourier/Plancherel estimate. -/
noncomputable section
namespace Wigner.Opposing.Tube

open MeasureTheory Set Real Complex
open scoped Interval

def separatedFiniteEnergyMeasureDot (l u W : ℝ) : Measure (ℝ×ℝ×ℝ) :=
  (volume.restrict (Icc l u)).prod
    ((volume.restrict (Ioo 0 (W^2))).prod (volume.restrict (Ioo 0 (W^2))))

def separatedFiniteEnergyBoxDot (l u W : ℝ) : Set (ℝ×ℝ×ℝ) :=
  Icc l u ×ˢ (Icc 0 (W^2) ×ˢ Icc 0 (W^2))

theorem separatedFiniteEnergyBox_ae_dot (l u W : ℝ) :
    ∀ᵐ q ∂separatedFiniteEnergyMeasureDot l u W,
      q∈separatedFiniteEnergyBoxDot l u W := by
  unfold separatedFiniteEnergyMeasureDot separatedFiniteEnergyBoxDot
  have h1 : ∀ᵐ z ∂(volume.restrict (Icc l u)), z∈Icc l u :=
    ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioo 0 (W^2))), x∈Icc 0 (W^2) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx => Ioo_subset_Icc_self hx)
  have h3 : ∀ᵐ xy ∂((volume.restrict (Ioo 0 (W^2))).prod
      (volume.restrict (Ioo 0 (W^2)))), xy∈Icc 0 (W^2) ×ˢ Icc 0 (W^2) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    filter_upwards [h2] with x hx
    filter_upwards [h2] with y hy
    exact ⟨hx,hy⟩
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod
    (measurableSet_Icc.prod measurableSet_Icc))).2
  filter_upwards [h1] with z hz
  filter_upwards [h3] with xy hxy
  exact ⟨hz,hxy⟩

theorem separatedFiniteEnergy_integral_eq_dot (l u W : ℝ)
    (F : ℝ×ℝ×ℝ→ℂ) (hF : ∀ q, q.2.1∉Ioo 0 (W^2) ∨ q.2.2∉Ioo 0 (W^2) → F q=0) :
    (∫ q,F q ∂separatedFiniteEnergyMeasureDot l u W) =
      ∫ q,F q ∂(volume.restrict (Icc l u)).prod (volume.prod volume) := by
  let μz : Measure ℝ := volume.restrict (Icc l u)
  let ν : Measure (ℝ×ℝ) := volume.prod volume
  let S := Ioo (0:ℝ) (W^2) ×ˢ Ioo 0 (W^2)
  change (∫ q,F q ∂μz.prod ((volume.restrict (Ioo 0 (W^2))).prod
    (volume.restrict (Ioo 0 (W^2))))) = ∫ q,F q ∂μz.prod ν
  rw [Measure.prod_restrict]
  change (∫ q,F q ∂μz.prod (ν.restrict S)) = _
  have h : μz.prod (ν.restrict S) = (μz.prod ν).restrict (univ ×ˢ S) := by
    calc
      _ = (μz.restrict univ).prod (ν.restrict S) := by rw [Measure.restrict_univ]
      _ = _ := Measure.prod_restrict _ _
  rw [h]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  apply hF
  simpa only [S,Set.mem_prod,mem_univ,true_and,not_and_or] using hq

theorem separatedFiniteBox_integrable_dot (l u W a c : ℝ)
    (F : ℝ→(ℝ×ℝ×ℝ)→ℂ)
    (hF : ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) => F x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a c)).prod (separatedFiniteEnergyMeasureDot l u W)) := by
  let K := Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hI := hF.integrableOn_compact (μ:=(volume:Measure ℝ).prod
    ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod volume))) hK
  unfold separatedFiniteEnergyMeasureDot
  simp only [Measure.prod_restrict]
  change IntegrableOn _ (Ioc a c ×ˢ (Icc l u ×ˢ (Ioo 0 (W^2) ×ˢ Ioo 0 (W^2)))) _
  apply hI.mono_set
  rintro ⟨g,z,x,y⟩ ⟨hg,hz,hx,hy⟩
  exact ⟨Ioc_subset_Icc_self hg,hz,Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩

/-- Exact Fubini/IBP combination for a fixed angle. Applied below to
the literal full physical phase and its sixth recurrence, not to an
absolute kernel. -/
theorem separatedFiniteBox_ibp_fubini_dot {l u W a c μ : ℝ} (hac : a≤c)
    (F G : ℝ→(ℝ×ℝ×ℝ)→ℂ)
    (hF : ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) => F x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W))
    (hG : ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) => G x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W))
    (hIBP : ∀ q∈separatedFiniteEnergyBoxDot l u W,
      ((μ:ℂ)*Complex.I)^6*(∫ g in a..c,F g q) = ∫ g in a..c,G g q) :
    ((μ:ℂ)*Complex.I)^6*
      (∫ g in Ioc a c, ∫ q,F g q ∂separatedFiniteEnergyMeasureDot l u W) =
      ∫ g in Ioc a c, ∫ q,G g q ∂separatedFiniteEnergyMeasureDot l u W := by
  let : SFinite (separatedFiniteEnergyMeasureDot l u W) := by
    unfold separatedFiniteEnergyMeasureDot
    infer_instance
  have hFi := separatedFiniteBox_integrable_dot l u W a c F hF
  have hGi := separatedFiniteBox_integrable_dot l u W a c G hG
  rw [integral_integral_swap hFi,integral_integral_swap hGi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [separatedFiniteEnergyBox_ae_dot l u W] with q hq
  simpa only [intervalIntegral.integral_of_le hac] using hIBP q hq

/-- The fixed-(g,theta) pair estimate survives finite g and theta
integration with the actual mu^-6 factor. No bound on the individual
kernel values is substituted for the oscillatory radial estimate. -/
theorem separatedFiniteBand_integrate_pair_dot {l u W a c A B μ lam P D : ℝ}
    (hac : a≤c) (hAB : A≤B) (hμ : 1≤μ) (_hlam : 0<lam) (hP : 0≤P) (hD : 0≤D)
    (F G : ℝ→ℝ→(ℝ×ℝ×ℝ)→ℂ)
    (hF : ∀ θ∈Icc A B, ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) => F θ x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W))
    (hG : ∀ θ∈Icc A B, ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) => G θ x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W))
    (hIBP : ∀ θ∈Icc A B, ∀ q∈separatedFiniteEnergyBoxDot l u W,
      ((μ:ℂ)*Complex.I)^6*(∫ g in a..c,F θ g q) = ∫ g in a..c,G θ g q)
    (hFixed : ∀ θ∈Icc A B, ∀ g∈Ioc a c,
      ‖(lam:ℂ)*(∫ q,G θ g q ∂separatedFiniteEnergyMeasureDot l u W)‖ ≤ D*(1+μ)^4) :
    ‖((lam*P:ℝ):ℂ)*(∫ θ in Icc A B,∫ g in Ioc a c,
        ∫ q,F θ g q ∂separatedFiniteEnergyMeasureDot l u W)‖ ≤
      16*P*D*(c-a)*(B-A)/μ^2 := by
  let J (θ : ℝ) := ∫ g in Ioc a c,∫ q,F θ g q ∂separatedFiniteEnergyMeasureDot l u W
  let H (θ : ℝ) := ∫ g in Ioc a c,∫ q,G θ g q ∂separatedFiniteEnergyMeasureDot l u W
  have hμ0 : 0<μ := zero_lt_one.trans_le hμ
  have hpre (θ : ℝ) (hθ : θ∈Icc A B) : ((μ:ℂ)*Complex.I)^6*J θ=H θ :=
    separatedFiniteBox_ibp_fubini_dot hac (F θ) (G θ) (hF θ hθ) (hG θ hθ) (hIBP θ hθ)
  have hH (θ : ℝ) (hθ : θ∈Icc A B) :
      ‖(lam:ℂ)*H θ‖≤(c-a)*(D*(1+μ)^4) := by
    unfold H
    rw [←integral_const_mul]
    have h := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ:=volume))
      (hFixed θ hθ)
    simpa [Real.volume_Ioc,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr hac),mul_comm] using h
  have hJ (θ : ℝ) (hθ : θ∈Icc A B) :
      ‖(lam:ℂ)*J θ‖≤16*(c-a)*D/μ^2 := by
    have h : μ^6*‖(lam:ℂ)*J θ‖=‖(lam:ℂ)*H θ‖ := by
      calc
        _ = ‖((μ:ℂ)*Complex.I)^6*((lam:ℂ)*J θ)‖ := by
          simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hμ0.le,
            Complex.norm_I,mul_one]
        _ = ‖(lam:ℂ)*(((μ:ℂ)*Complex.I)^6*J θ)‖ := by rw [mul_left_comm]
        _ = _ := by rw [hpre θ hθ]
    have hh : (1+μ)^4≤16*μ^4 := by
      calc
        _ ≤ (2*μ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    have hD0 : 0≤(c-a)*D := mul_nonneg (sub_nonneg.mpr hac) hD
    have h' : μ^6 * ‖(lam:ℂ)*J θ‖≤16*(c-a)*D*μ^4 := by
      rw [h]
      calc
        _ ≤ (c-a)*(D*(1+μ)^4) := hH θ hθ
        _ = ((c-a)*D)*(1+μ)^4 := by ring
        _ ≤ ((c-a)*D)*(16*μ^4) := mul_le_mul_of_nonneg_left hh hD0
        _ = _ := by ring
    apply (le_div_iff₀ (sq_pos_of_pos hμ0)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : 0<μ^4)
    convert h' using 1 <;> ring
  change ‖((lam*P:ℝ):ℂ)*(∫ θ in Icc A B,J θ)‖≤_
  have hθ := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ:=volume)) hJ
  rw [integral_const_mul] at hθ
  have hθ' : ‖(lam:ℂ)*(∫ θ in Icc A B,J θ)‖ ≤
      (B-A)*(16*(c-a)*D/μ^2) := by
    simpa [Real.volume_Icc,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr hAB),mul_comm] using hθ
  push_cast
  rw [mul_comm (lam:ℂ),mul_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg hP]
  calc
    _ ≤ P*((B-A)*(16*(c-a)*D/μ^2)) := mul_le_mul_of_nonneg_left hθ' hP
    _ = _ := by ring

#print axioms separatedFiniteEnergyBox_ae_dot
#print axioms separatedFiniteEnergy_integral_eq_dot
#print axioms separatedFiniteBox_integrable_dot
#print axioms separatedFiniteBox_ibp_fubini_dot
#print axioms separatedFiniteBand_integrate_pair_dot

end Wigner.Opposing.Tube
