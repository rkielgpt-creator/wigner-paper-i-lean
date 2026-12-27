module
public import WignerOpposingSeparatedPhysicalParameterGuardDot
public import WignerOpposingTubeAngularRadialNormalizationDot

@[expose] public section

/-! Literal final output/input order and angular normalization.
The Fourier proof was bilinear in (U,V) and produced kernel D in
(output V,input U). Transpose to the manuscript's physical
(output U,input V). The full unnormalized theta integral is the
Bessel angular integral (2*pi)^(-1) times that integral, multiplied
by the radial factor 2*pi^2, hence the final factor is pi, not 2*pi^2.
No oscillatory proof is repeated. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set Real Complex MeasureTheory SchwartzMap
open scoped SchwartzMap ComplexConjugate Interval

/-- Actual physical row data = π times the scalar transpose of D.
This is not the Hermitian adjoint: no conjugation of kernel values. -/
def separatedPhysicalOutputDataDot (D : FiniteRectKernelDot) : FiniteRectKernelDot where
  K p := (Real.pi:ℂ)*D.K p.swap
  output := D.input
  input := D.output
  outputMeasurable := D.inputMeasurable
  inputMeasurable := D.outputMeasurable
  outputFinite := D.inputFinite
  inputFinite := D.outputFinite
  measurable := measurable_const.mul (D.measurable.comp measurable_swap)
  M := Real.pi*D.M
  Mnonneg := mul_nonneg Real.pi_pos.le D.Mnonneg
  cap p := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (D.cap p.swap) Real.pi_pos.le
  support p hp := by
    have hh : p.swap.1∉D.output ∨ p.swap.2∉D.input :=
      hp.elim (fun h=>Or.inr h) (fun h=>Or.inl h)
    rw [D.support p.swap hh,mul_zero]

theorem separatedPhysicalAngularFactor_dot :
    (2*Real.pi^2)/(2*Real.pi)=Real.pi := by
  field_simp [Real.pi_ne_zero]

/-- Exact native angular normalization from the actual probability
radial eigenvalue. The full complex angular mean has the physical
order n+1 and unnormalized angle measure on the right. -/
theorem separatedPhysicalProbability_radial_factor_dot {u v : ℝ} (hu : 0<u) (hv : 0<v)
    {C : ℂ} (hC : C≠0) (n : ℕ) :
    (Real.pi:ℂ)^2*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)*
      angularExponentialEigenvalue n (C*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)) =
      (Real.pi:ℂ)*(∫ θ in 0..2*Real.pi,
        angularComplexPhase (n+1) (C*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)) θ)/C := by
  rw [probability_radial_harmonic_factor hu hv hC n,angularBessel_full_complex_mean]
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ,hC]

/-- Literal scalar transpose is the same bilinear row in the
opposite ordered pair, with conjugated tests as appropriate for
the complex Hermitian operator pairing. -/
theorem separatedPhysicalOutput_pair_dot (D : FiniteRectKernelDot)
    (f v : ℝ→ℂ) :
    schurPairDot volume volume (separatedPhysicalOutputDataDot D).K f v =
      (Real.pi:ℂ)*schurPairDot volume volume D.K (fun x=>conj (v x)) (fun x=>conj (f x)) := by
  unfold schurPairDot separatedPhysicalOutputDataDot
  rw [←integral_const_mul,←integral_prod_swap (fun p : ℝ×ℝ =>
    (Real.pi:ℂ)*(conj (conj (f p.1))*D.K p*conj (v p.2)))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Prod.fst_swap,Prod.snd_swap,Complex.conj_conj]
  ring

/-- The exact π-scaled transpose cannot increase the norm by more
than π. This is the usual J D* J argument in literal kernel form,
proved here with the existing dense-test finite-kernel theorem. -/
theorem separatedPhysicalOutput_norm_dot (D : FiniteRectKernelDot) (W : ℝ)
    (hout : D.output=separatedEnergyIntervalDot W) (hin : D.input=separatedEnergyIntervalDot W) :
    ‖finiteKernelOperatorDot (separatedPhysicalOutputDataDot D)‖ ≤
      Real.pi*‖finiteKernelOperatorDot D‖ := by
  let T := finiteKernelOperatorDot D
  apply separatedFiniteKernel_norm_of_interior_test_dot _ W (Real.pi*‖T‖) (by positivity) hin hout
  intro f v hf hv _ _
  let fc := separatedConjugateSchwartzDot f hf
  let vc := separatedConjugateSchwartzDot v hv
  have hEq : schurPairDot volume volume D.K vc fc =
      inner ℂ (fc.toLp 2 volume) (T (vc.toLp 2 volume)) :=
    (separatedFiniteKernel_pair_representatives_dot D _ _ vc fc
      (vc.coeFn_toLp two_ne_zero volume) (fc.coeFn_toLp two_ne_zero volume)).symm
  have hFc : ‖fc.toLp 2 volume‖=Real.sqrt (∫ x,‖f x‖^2) := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero,←separatedEnergy_norm_toLp_dot (fc.memLp 2 two_ne_zero volume)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun r : ℝ=>r^2) (Complex.norm_conj (f x))
  have hVc : ‖vc.toLp 2 volume‖=Real.sqrt (∫ x,‖v x‖^2) := by
    rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero,←separatedEnergy_norm_toLp_dot (vc.memLp 2 two_ne_zero volume)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun r : ℝ=>r^2) (Complex.norm_conj (v x))
  rw [separatedPhysicalOutput_pair_dot]
  change ‖(Real.pi:ℂ)*schurPairDot volume volume D.K vc fc‖≤_
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ Real.pi*(‖fc.toLp 2 volume‖*‖T (vc.toLp 2 volume)‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) Real.pi_pos.le
    _ ≤ Real.pi*(‖fc.toLp 2 volume‖*(‖T‖*‖vc.toLp 2 volume‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
        Real.pi_pos.le
    _ = _ := by rw [hFc,hVc]; ring

/-- The true physical output/input convention, and the exact
angular factor. The inner product contains the conjugate physical
output wave in U, not in V. -/
def SeparatedPhysicalOutputRowBoundDot (e L : ℝ) (j : ℕ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (q R η n G l u W cap : ℝ) : Prop :=
  ∃ D : FiniteRectKernelDot,
    D.output=separatedEnergyIntervalDot W ∧ D.input=separatedEnergyIntervalDot W ∧
    ‖finiteKernelOperatorDot D‖≤cap ∧
    ∀ f v : 𝓢(ℝ,ℂ),∀ _hF : HasCompactSupport (f:ℝ→ℂ),∀ hV : HasCompactSupport (v:ℝ→ℂ),
      inner ℂ (v.toLp 2 volume) (finiteKernelOperatorDot D (f.toLp 2 volume)) =
        (Real.pi:ℂ)*separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot q R η n G l u W
          (separatedConjugateSchwartzDot v hV) f

/-- Consume either exact intermediate or high row theorem and get
the actual manuscript physical radial operator, with the correct
angular normalization and output/input orientation. -/
theorem separatedPhysicalOutputRow_of_transpose_dot {e L : ℝ} {j : ℕ}
    {χTube ζ χz χg : ℝ→ℝ} {χroot : SeparatedAmplitudeChartDot→ℝ}
    {q R η n G l u W cap : ℝ}
    (h : SeparatedPhysicalRowBoundDot e L j χTube ζ χz χg χroot q R η n G l u W cap) :
    SeparatedPhysicalOutputRowBoundDot e L j χTube ζ χz χg χroot q R η n G l u W (Real.pi*cap) := by
  obtain ⟨D,hout,hin,hNorm,hPair⟩ := h
  refine ⟨separatedPhysicalOutputDataDot D,hin,hout,
    (separatedPhysicalOutput_norm_dot D W hout hin).trans
      (mul_le_mul_of_nonneg_left hNorm Real.pi_pos.le),?_⟩
  intro f v hF hV
  let fc := separatedConjugateSchwartzDot f hF
  let vc := separatedConjugateSchwartzDot v hV
  let hfC := (separatedConjugateSchwartz_support_dot f hF).1
  have h1 : schurPairDot volume volume D.K vc fc =
      inner ℂ (fc.toLp 2 volume) (finiteKernelOperatorDot D (vc.toLp 2 volume)) :=
    (separatedFiniteKernel_pair_representatives_dot D _ _ vc fc
      (vc.coeFn_toLp two_ne_zero volume) (fc.coeFn_toLp two_ne_zero volume)).symm
  rw [separatedFiniteKernel_pair_representatives_dot (separatedPhysicalOutputDataDot D) _ _ f v
    (f.coeFn_toLp two_ne_zero volume) (v.coeFn_toLp two_ne_zero volume),separatedPhysicalOutput_pair_dot]
  change (Real.pi:ℂ)*schurPairDot volume volume D.K vc fc=_
  rw [h1,hPair vc fc hfC]
  have hDouble : (separatedConjugateSchwartzDot fc hfC : ℝ→ℂ)=(f:ℝ→ℂ) := by
    funext x
    change conj (conj (f x))=f x
    exact Complex.conj_conj _
  rw [hDouble]

#print axioms separatedPhysicalAngularFactor_dot
#print axioms separatedPhysicalProbability_radial_factor_dot
#print axioms separatedPhysicalOutput_pair_dot
#print axioms separatedPhysicalOutput_norm_dot
#print axioms separatedPhysicalOutputRow_of_transpose_dot

end Wigner.Opposing.Tube
