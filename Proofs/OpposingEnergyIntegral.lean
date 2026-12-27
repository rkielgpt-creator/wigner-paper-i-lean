module
public import OpposingEnergyChart
public import OpposingGlobalPhysicalTubeDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingGlobal (globalTubeWeight_continuous)
open scoped ContDiff

abbrev RetainedBandPoint := ℝ × ℝ × ℝ × ℝ × ℝ

def retainedBandMeasure (G l u W : ℝ) : Measure RetainedBandPoint :=
  (volume.restrict (Icc (0:ℝ) (2*Real.pi))).prod
    ((volume.restrict (Ioc (-G) G)).prod (separatedFiniteEnergyMeasureDot l u W))

def retainedBandBox (G l u W : ℝ) : Set RetainedBandPoint :=
  Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (-G) G ×ˢ separatedFiniteEnergyBoxDot l u W

private theorem retained_freq_ne {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    frequency σ τ ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  exact hσ.ne' (by simpa [frequency] using h')

private theorem retained_coeff_ne {b σ τ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ) (t : ℝ) :
    coeffC b (frequency σ τ) t ≠ 0 := by
  rw [separated_coeffC_detuning_dot hb.ne' hτ.ne' (retained_freq_ne hσ τ)]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero two_ne_zero (retained_freq_ne hσ τ))
  intro h
  have h' := congrArg Complex.im h
  have h0 : 2*σ*τ = 0 := by
    simpa [pow_two,Complex.mul_im,Complex.mul_re] using h'
  exact (by positivity : 0 < 2*σ*τ).ne' h0

private theorem retained_coeff_cont {b σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun x : ℝ × ℝ => coeffA b (frequency σ x.1) x.2) ∧
    Continuous (fun x : ℝ × ℝ => coeffB b (frequency σ x.1) x.2) ∧
    Continuous (fun x : ℝ × ℝ => coeffC b (frequency σ x.1) x.2) := by
  have hF : Continuous (fun x : ℝ × ℝ => frequency σ x.1) := by unfold frequency; fun_prop
  have hi := hF.inv₀ (fun p => retained_freq_ne hσ p.1)
  unfold coeffA coeffB coeffC uMinus uPlus
  refine ⟨?_,?_,?_⟩ <;> apply Continuous.add <;> first | (apply Continuous.mul; exacts [by fun_prop,hi]) | fun_prop

/-- The scalar is continuous on the positive frequency chart, where
the angular factor in the denominator is nonzero. -/
theorem retainedBandScalar_continuousOn {e σ q : ℝ} (he : 0 < e) (hσ : 0 < σ)
    (hq : 0 < q) (η : ℝ) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => separatedPhysicalBandScalarDot e σ q p.1 p.2 η j)
      (Ioi 0 ×ˢ Ioi 0) := by
  let P (x : ℝ × ℝ) := (q*x.1,x.2)
  have hP : Continuous P := by unfold P; fun_prop
  have hb : 0 < shearB e := by unfold shearB; positivity
  have hW := (globalTubeWeight_continuous he hσ (1/σ) j).comp hP
  have hF : Continuous (fun x : ℝ × ℝ => frequency σ (q*x.1)) := by unfold frequency; fun_prop
  have hC : Continuous (fun x : ℝ × ℝ => coeffC (shearB e) (frequency σ (q*x.1)) x.2) :=
    (retained_coeff_cont hσ).2.2.comp hP
  have h1 : ContinuousOn (fun x : ℝ × ℝ => 4*shearB e*(q*x.1)/x.2)
      (Ioi 0 ×ˢ Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuous_snd.continuousOn (fun _ h => ne_of_gt h.2)
  have h2 : ContinuousOn (fun x : ℝ × ℝ => (η:ℂ)/coeffC (shearB e) (frequency σ (q*x.1)) x.2)
      (Ioi 0 ×ˢ Ioi 0) :=
    continuousOn_const.div hC.continuousOn (fun x h => retained_coeff_ne hb hσ (mul_pos hq h.1) x.2)
  have h3 : Continuous (fun x : ℝ × ℝ =>
      ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency σ (q*x.1))^2)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) ?_
    intro x
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hb.ne')) (retained_freq_ne hσ _))
  unfold separatedPhysicalBandScalarDot
  exact ((((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).mul h2).mul
    h3.continuousOn).mul hW.continuousOn)

private theorem retainedBandGaussian_continuous {b σ : ℝ} (hσ : 0 < σ) (q η n : ℝ) :
    Continuous (fun x : RetainedBandPoint =>
      separatedOriginalPhysicalGaussianDot b σ q x.2.2.1 η x.2.1 n x.1 x.2.2.2.1 x.2.2.2.2) := by
  let P (x : RetainedBandPoint) := (q*x.2.2.1,angularT b (q*x.2.2.1) (η*x.2.1))
  have hP : Continuous P := by unfold P angularT; fun_prop
  obtain ⟨hA,hB,hC⟩ := retained_coeff_cont (b:=b) hσ
  have hA' := hA.comp hP
  have hB' := hB.comp hP
  have hC' := hC.comp hP
  simp only [Function.comp_def,P] at hA' hB' hC'
  dsimp only [separatedOriginalPhysicalGaussianDot]
  refine Continuous.cexp (Continuous.sub (Continuous.add (Continuous.sub
    (hA'.neg.mul ?_) (hB'.mul ?_)) (hC'.mul ?_)) ?_) <;> fun_prop

def retainedBandValue (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (χroot : SeparatedAmplitudeChartDot → ℝ) (q R η n : ℝ)
    (f v : ℝ → ℂ) (x : RetainedBandPoint) : ℂ :=
  separatedOriginalPhysicalIntegrandDot e L j χTube ζ χz χg χroot
    q R η n f v x.1 x.2.1 x.2.2

/-- Absolute integrability is needed here only for a fixed finite
band. No uniform-in-scale estimate of the absolute integral is used. -/
theorem retainedBand_integrable {e L q R η G l u W : ℝ} (j : ℕ) (n : ℝ)
    (he : 0 < e) (hq : 0 < q) (hR : 0 < R) (hη : 0 < η)
    (hl : 0 < l) (hsmall : η*G ≤ q*l/4)
    {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube) (hζ : Continuous ζ)
    (hz : Continuous χz) (hg : Continuous χg)
    {χroot : SeparatedAmplitudeChartDot → ℝ} (hroot : Continuous χroot)
    {f v : ℝ → ℂ} (hf : Continuous f) (hv : Continuous v) :
    Integrable (retainedBandValue e L j χTube ζ χz χg χroot q R η n f v)
      (retainedBandMeasure G l u W) := by
  let K := retainedBandBox G l u W
  let b := shearB e
  let σ := 1/R
  have hσ : 0 < σ := by unfold σ; positivity
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  let Z (x : RetainedBandPoint) := x.2.2.1
  let T (x : RetainedBandPoint) := angularT b (q*Z x) (η*x.2.1)
  let P (x : RetainedBandPoint) := separatedPhysicalEnergyPointDot q R η (σ/η) x.2.1 x.1 x.2.2
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hT : Continuous T := by unfold T angularT; fun_prop
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [P,separatedPhysicalEnergyPointDot,separatedPhysicalChartPointDot] <;> fun_prop
  have hmap : MapsTo (fun x => (Z x,T x)) K (Ioi 0 ×ˢ Ioi 0) := by
    intro x hx
    have hgl : |x.2.1| ≤ G := abs_le.mpr hx.2.1
    have hzl : l ≤ Z x := hx.2.2.1.1
    have hdet : |η*x.2.1| ≤ q*Z x/4 := by
      rw [abs_mul,abs_of_pos hη]
      exact (mul_le_mul_of_nonneg_left hgl hη.le).trans (hsmall.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzl hq.le) (by norm_num)))
    have hRad := (separatedT_lower_dot hb (mul_pos hq hl)
      (mul_le_mul_of_nonneg_left hzl hq.le) hdet).2.2
    exact ⟨hl.trans_le hzl,show 0 < T x by unfold T angularT; positivity⟩
  have hSc := (retainedBandScalar_continuousOn he hσ hq η j).comp
    (hZ.prodMk hT).continuousOn hmap
  have hCut : Continuous (fun x => separatedOriginalPhysicalCutoffDot b σ q (Z x) η x.2.1 L
      χTube ζ χz χg χroot (P x)) := by
    unfold separatedOriginalPhysicalCutoffDot center angularT
    fun_prop
  have hG := retainedBandGaussian_continuous (b:=b) hσ q η n
  have htest : Continuous (fun x : RetainedBandPoint => f x.2.2.2.1 * v x.2.2.2.2) := by fun_prop
  have hV : ContinuousOn (retainedBandValue e L j χTube ζ χz χg χroot q R η n f v) K :=
    (((Complex.continuous_ofReal.comp hCut).continuousOn.mul hSc).mul hG.continuousOn).mul
      htest.continuousOn
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hI := hV.integrableOn_compact
    (μ:=(volume:Measure ℝ).prod ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod
      ((volume:Measure ℝ).prod volume)))) hK
  unfold retainedBandMeasure separatedFiniteEnergyMeasureDot
  simp only [Measure.prod_restrict]
  apply hI.mono_set
  rintro ⟨θ,g,z,U,V⟩ ⟨hθ,hg',hz',hU,hV'⟩
  exact ⟨hθ,Ioc_subset_Icc_self hg',hz',Ioo_subset_Icc_self hU,Ioo_subset_Icc_self hV'⟩

theorem retainedBand_pair_eq {e L q R η n G l u W : ℝ} {j : ℕ}
    {χTube ζ χz χg : ℝ → ℝ} {χroot : SeparatedAmplitudeChartDot → ℝ}
    {f v : ℝ → ℂ}
    (h : Integrable (retainedBandValue e L j χTube ζ χz χg χroot q R η n f v)
      (retainedBandMeasure G l u W)) :
    separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot q R η n G l u W f v =
    ∫ x, retainedBandValue e L j χTube ζ χz χg χroot q R η n f v x
      ∂retainedBandMeasure G l u W := by
  let : SFinite (separatedFiniteEnergyMeasureDot l u W) := by
    unfold separatedFiniteEnergyMeasureDot
    infer_instance
  unfold retainedBandMeasure at *
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with θ hθ
  rw [integral_prod _ hθ]
  rfl

#print axioms retainedBandScalar_continuousOn
#print axioms retainedBand_integrable
#print axioms retainedBand_pair_eq
end Wigner.Opposing.Tube
