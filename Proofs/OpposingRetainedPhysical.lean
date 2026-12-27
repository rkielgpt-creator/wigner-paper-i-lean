module
public import OpposingRetainedHarmonic

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open MeasureTheory Set

/-- Original τ,t mask. The χz and χg factors select the original
frequency and signed-detuning intervals at scales q and η. -/
def retainedOriginalMask (e L : ℝ) (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (R q η τ t : ℝ) (p : ℝ × ℝ) : ℝ :=
  χz (τ/q)*χg (gamma (shearB e) τ t/η)*E p*
    χTube (t-center (shearB e) τ) * (1-ζ (τ/(1/R))) *
    (1-ζ ((t-center (shearB e) τ)/(L*(1/R))))

/-- The actual weighted Gaussian of harmonic degree ℓ with energies
U,V in units of Rq², before changing either frequency coordinate. -/
def retainedOriginalModeValue (e L : ℝ) (j ℓ : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (R q η τ t : ℝ) (f v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (retainedOriginalMask e L χTube ζ χz χg E R q η τ t p : ℂ) *
    tubeWeight e (1/R) τ t R j *
    ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency (1/R) τ)^2)⁻¹ *
    retainedRadialGaussian (shearB e) (1/R) τ t (R*q^2) p.1 p.2 ℓ * (f p.1*v p.2)

def retainedOriginalModePair (e L : ℝ) (j ℓ : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (R q η l u W : ℝ) (f v : ℝ → ℂ) : ℂ :=
  ∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ), ∫ p,
    retainedOriginalModeValue e L j ℓ χTube ζ χz χg E R q η τ t f v p
      ∂retainedUVMeasure W

theorem retained_mode_value_eq {e q R η z g : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hη : 0 < η) (hz : 0 < z) (hs : |η*g| ≤ q*z/4)
    (L : ℝ) (j ℓ : ℕ) (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (f v : ℝ → ℂ) {p : ℝ × ℝ} (hU : 0 < p.1) (hV : 0 < p.2) :
    let t := angularT (shearB e) (q*z) (η*g)
    (q*(4*shearB e*(q*z)/t*η)) •
      retainedOriginalModeValue e L j ℓ χTube ζ χz χg E R q η (q*z) t f v p =
      (Real.pi:ℂ) * ∫ θ in Icc (0:ℝ) (2*Real.pi), retainedBandValue e L j χTube ζ χz χg
        (retainedEnergyRoot E) q R η (↑(ℓ+1:ℕ)) f v (θ,g,z,p) := by
  intro t
  let b := shearB e
  let σ := 1/R
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hσ : 0 < σ := by unfold σ; positivity
  have hRad := (separatedT_lower_dot hb (mul_pos hq hz) le_rfl hs).2.2
  have hγ : gamma b (q*z) t/η = g := by
    rw [separated_gamma_angularT_dot hb0.ne' (mul_pos hq hz).ne' hRad.le]
    exact mul_div_cancel_left₀ _ hη.ne'
  let m := retainedOriginalMask e L χTube ζ χz χg E R q η (q*z) t p
  let D := separatedPhysicalBandScalarDot e σ q z t η j
  let T (θ : ℝ) := separatedOriginalPhysicalGaussianDot b σ q z η g (↑(ℓ+1:ℕ)) θ p.1 p.2
  have hval (θ : ℝ) :
      retainedBandValue e L j χTube ζ χz χg (retainedEnergyRoot E) q R η (↑(ℓ+1:ℕ)) f v
        (θ,g,z,p) = (m:ℂ) * D * T θ * (f p.1*v p.2) := by
    have hxy : retainedEnergyRoot E (separatedPhysicalEnergyPointDot q R η (σ/η) g θ (z,p)) =
        E p := by
      change E ((Real.sqrt p.1)^2,(Real.sqrt p.2)^2) = E p
      rw [Real.sq_sqrt hU.le,Real.sq_sqrt hV.le]
    have hmask : separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg
        (retainedEnergyRoot E) (separatedPhysicalEnergyPointDot q R η (σ/η) g θ (z,p)) = m := by
      unfold separatedOriginalPhysicalCutoffDot m retainedOriginalMask
      rw [hxy,mul_div_cancel_left₀ z hq.ne',hγ]
    change ((separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg
      (retainedEnergyRoot E) (separatedPhysicalEnergyPointDot q R η (σ/η) g θ (z,p)) : ℝ):ℂ) *
        D * T θ * (f p.1*v p.2) = _
    rw [hmask]
  simp_rw [hval]
  rw [integral_mul_const,integral_const_mul]
  change (q*(4*b*(q*z)/t*η)) • ((m:ℂ)*tubeWeight e σ (q*z) t R j*
    ((4*(Real.pi:ℂ)*(b:ℂ)*frequency σ (q*z))^2)⁻¹ *
    retainedRadialGaussian b σ (q*z) t (R*q^2) p.1 p.2 ℓ * (f p.1*v p.2)) = _
  have hK : R*q^2 = q^2/σ := by unfold σ; field_simp
  have hR' : 1/σ = R := by unfold σ; simp
  have hf := retained_harmonic_gaussian hb0 hσ hq hz hU hV η g ℓ
  dsimp only at hf
  rw [hK,hf,Complex.real_smul]
  unfold D separatedPhysicalBandScalarDot
  rw [hR']
  dsimp only [T,t,b]
  push_cast
  ring

/-- The original positive-frequency mode pair reduces to the physical
panel integral. The inverse signed chart, time Jacobian, harmonic
index and all factors of π are discharged here. -/
theorem retained_original_mode_pair_eq {e L q R η G l u W : ℝ} (j ℓ : ℕ)
    (he : 0 < e) (hq : 0 < q) (hR : 0 < R) (hη : 0 < η)
    (hl : 0 < l) (hs : η*G ≤ q*l/4)
    {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube) (hζ : Continuous ζ)
    (hz : Continuous χz) (hg : Continuous χg) (hgs : ∀ g, G < |g| → χg g = 0)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    {f v : ℝ → ℂ} (hf : Continuous f) (hv : Continuous v) :
    retainedOriginalModePair e L j ℓ χTube ζ χz χg E R q η l u W f v =
      (Real.pi:ℂ) * retainedEnergyPanelPair e L j χTube ζ χz χg E
        q R η (↑(ℓ+1:ℕ)) G l u W f v := by
  have hb : 1 ≤ shearB e := by unfold shearB; nlinarith [sq_nonneg e]
  have hxy : Continuous (retainedEnergyRoot E) :=
    hE.comp (by fun_prop : Continuous (fun p : SeparatedAmplitudeChartDot => ((p 8)^2,(p 9)^2)))
  have hi := retainedBand_integrable (L:=L) (u:=u) (W:=W) j (↑(ℓ+1:ℕ))
    he hq hR hη hl hs hTube hζ hz hg hxy hf hv
  let F (τ t : ℝ) := ∫ p, retainedOriginalModeValue e L j ℓ χTube ζ χz χg E R q η τ t f v p
    ∂retainedUVMeasure W
  have hOff (τ : ℝ) (_ : τ ∈ Icc (q*l) (q*u)) (t : ℝ) (_ : 0 < t)
      (h : G < |gamma (shearB e) τ t/η|) : F τ t = 0 := by
    simp only [F,retainedOriginalModeValue,retainedOriginalMask,hgs _ h,mul_zero,
      zero_mul,Complex.ofReal_zero,integral_zero]
  rw [retainedEnergy_panel_pair_eq,retainedBand_pair_eq hi,retainedBand_fubini hi]
  change (∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ), F τ t) = _
  rw [retained_positive_chart hb hq hη hl hs F hOff,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hzl
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro g hgG
  dsimp only [F]
  rw [← integral_const_mul,← integral_smul]
  have hdet : |η*g| ≤ q*z/4 := by
    rw [abs_mul,abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr (Ioc_subset_Icc_self hgG)) hη.le).trans
      (hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzl.1 hq.le) (by norm_num)))
  unfold retainedUVMeasure
  rw [Measure.prod_restrict]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  exact retained_mode_value_eq hq hR hη (hl.trans_le hzl.1) hdet L j ℓ χTube ζ χz χg E f v
    hp.1.1 hp.2.1

#print axioms retained_mode_value_eq
#print axioms retained_original_mode_pair_eq
end Wigner.Opposing.Tube
