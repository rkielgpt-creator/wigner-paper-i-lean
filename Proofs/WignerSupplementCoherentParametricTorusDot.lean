module
public import WignerSupplementCoherentActualDerivativesDot
public import WignerSupplementCoherentTorusHSDot
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
/-! Supplement (5.4) compact parameter differentiation under the
literal double-torus coefficient integral. Derivatives are taken on
scalar coherent kernels and their physical matrix entries; this
does not assume a bounded global derivative of the metaplectic
operator. -/
open Complex MeasureTheory Matrix Filter
open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

structure SmoothTorusFamilyDot {d:ℕ} (F:XYDot→CoherentTorusPairDot d→ℂ) (u:Set XYDot) : Prop where
  open_u : IsOpen u
  diff2 : ∀ p∈u,∀ t,ContDiffAt ℝ 2 (fun x=>F x t) p
  continuous0 : ContinuousOn (Function.uncurry F) (u ×ˢ Set.univ)
  continuous1 : ContinuousOn
    (fun z:XYDot×CoherentTorusPairDot d=>fderiv ℝ (fun p=>F p z.2) z.1)
      (u ×ˢ Set.univ)
  continuous2x : ContinuousOn
    (fun z:XYDot×CoherentTorusPairDot d=>
      fderiv ℝ (coherentPartialDot axisXDot (fun p=>F p z.2)) z.1)
      (u ×ˢ Set.univ)

theorem compactTorus_partial_integral_dot {d:ℕ}
    (F:XYDot→CoherentTorusPairDot d→ℂ) {u:Set XYDot} (hu:IsOpen u)
    {p:XYDot} (hp:p∈u) (v:XYDot)
    (h0:ContinuousOn (Function.uncurry F) (u ×ˢ Set.univ))
    (h1:∀ t,DifferentiableOn ℝ (fun x=>F x t) u)
    (hd:ContinuousOn (fun z:XYDot×CoherentTorusPairDot d=>fderiv ℝ (fun x=>F x z.2) z.1)
      (u ×ˢ Set.univ)) :
    HasFDerivAt (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d)
      (∫ t,fderiv ℝ (fun x=>F x t) p ∂coherentTorusPairMeasureDot d) p ∧
      coherentPartialDot v (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d) p =
        ∫ t,coherentPartialDot v (fun x=>F x t) p ∂coherentTorusPairMeasureDot d := by
  have h := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ:=coherentTorusPairMeasureDot d) (F:=F) (x₀:=p)
    (u:=u) (k:=Set.univ) (s:=Set.univ) (hu.mem_nhds hp)
    isCompact_univ MeasurableSet.univ (measure_ne_top _ _) (Set.Subset.rfl)
    h0 (fun t _=>h1 t) hd
  simp only [Measure.restrict_univ] at h
  refine ⟨h,?_⟩
  unfold coherentPartialDot
  rw [h.fderiv]
  have hc : Continuous (fun t:CoherentTorusPairDot d=>fderiv ℝ (fun x=>F x t) p) := by
    rw [←continuousOn_univ]
    exact hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t _=>⟨hp,Set.mem_univ _⟩)
  exact ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem smoothTorus_first_integral_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u) (v:XYDot) :
    coherentPartialDot v (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d) p =
      ∫ t,coherentPartialDot v (fun x=>F x t) p ∂coherentTorusPairMeasureDot d :=
  (compactTorus_partial_integral_dot F hF.open_u hp v hF.continuous0
    (fun t x hx=>(hF.diff2 x hx t).differentiableAt (by norm_num) |>.differentiableWithinAt)
    hF.continuous1).2

theorem smoothTorus_mixed_integral_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u) :
    coherentPartialDot axisYDot (coherentPartialDot axisXDot
      (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d)) p =
      ∫ t,coherentPartialDot axisYDot (coherentPartialDot axisXDot
        (fun x=>F x t)) p ∂coherentTorusPairMeasureDot d := by
  let FX:XYDot→CoherentTorusPairDot d→ℂ :=
    fun x t=>coherentPartialDot axisXDot (fun y=>F y t) x
  have he : coherentPartialDot axisXDot (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d) =ᶠ[𝓝 p]
      fun x=>∫ t,FX x t ∂coherentTorusPairMeasureDot d := by
    filter_upwards [hF.open_u.mem_nhds hp] with x hx
    exact smoothTorus_first_integral_dot hF hx axisXDot
  have h0 : ContinuousOn (Function.uncurry FX) (u×ˢ Set.univ) :=
    (ContinuousLinearMap.apply ℝ ℂ axisXDot).continuous.comp_continuousOn hF.continuous1
  have h1 : ∀ t,DifferentiableOn ℝ (fun x=>FX x t) u :=
    fun t x hx=>(partial_diff_of_C2_dot (hF.diff2 x hx t)).differentiableWithinAt
  unfold coherentPartialDot at *
  rw [he.fderiv_eq]
  exact (compactTorus_partial_integral_dot FX hF.open_u hp axisYDot h0 h1 hF.continuous2x).2

theorem smoothTorus_derivative_integral_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u) (α:Fin 4) :
    coherentDerivativeDot α (fun x=>∫ t,F x t ∂coherentTorusPairMeasureDot d) p =
      ∫ t,coherentDerivativeDot α (fun x=>F x t) p ∂coherentTorusPairMeasureDot d := by
  fin_cases α
  · rfl
  · exact smoothTorus_first_integral_dot hF hp axisXDot
  · exact smoothTorus_first_integral_dot hF hp axisYDot
  · exact smoothTorus_mixed_integral_dot hF hp

theorem smoothTorus_derivative_angle_cont_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u) (α:Fin 4) :
    Continuous (fun t=>coherentDerivativeDot α (fun x=>F x t) p) := by
  rw [←continuousOn_univ]
  let g:=fun t:CoherentTorusPairDot d=>(p,t)
  have hg : Continuous g:=continuous_const.prodMk continuous_id
  have hmap : Set.MapsTo g Set.univ (u×ˢ Set.univ):=fun t _=>⟨hp,Set.mem_univ _⟩
  fin_cases α
  · exact hF.continuous0.comp hg.continuousOn hmap
  · exact ((ContinuousLinearMap.apply ℝ ℂ axisXDot).continuous.comp_continuousOn
      hF.continuous1).comp hg.continuousOn hmap
  · exact ((ContinuousLinearMap.apply ℝ ℂ axisYDot).continuous.comp_continuousOn
      hF.continuous1).comp hg.continuousOn hmap
  · exact ((ContinuousLinearMap.apply ℝ ℂ axisYDot).continuous.comp_continuousOn
      hF.continuous2x).comp hg.continuousOn hmap

theorem smoothTorus_mul_angle_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) (g:CoherentTorusPairDot d→ℂ)
    (hg:Continuous g) :
    SmoothTorusFamilyDot (fun x t=>F x t*g t) u := by
  refine ⟨hF.open_u,?_ ,?_,?_,?_⟩
  · intro p hp t
    exact (hF.diff2 p hp t).mul contDiffAt_const
  · exact hF.continuous0.mul (hg.comp continuous_snd).continuousOn
  · have he (z:XYDot×CoherentTorusPairDot d) (hz:z∈u×ˢ Set.univ) :
        fderiv ℝ (fun p=>F p z.2*g z.2) z.1 =
          (g z.2) • fderiv ℝ (fun p=>F p z.2) z.1 := by
      rw [fderiv_mul_const (hF.diff2 z.1 hz.1 z.2 |>.differentiableAt (by norm_num))]
    exact ((hg.comp continuous_snd).continuousOn.smul hF.continuous1).congr
      (fun z hz=>he z hz)
  · have he (z:XYDot×CoherentTorusPairDot d) (hz:z∈u×ˢ Set.univ) :
        fderiv ℝ (coherentPartialDot axisXDot (fun p=>F p z.2*g z.2)) z.1 =
          (g z.2) • fderiv ℝ (coherentPartialDot axisXDot (fun p=>F p z.2)) z.1 := by
      have hEq : coherentPartialDot axisXDot (fun p=>F p z.2*g z.2) =ᶠ[𝓝 z.1]
          fun p=>coherentPartialDot axisXDot (fun y=>F y z.2) p*g z.2 := by
        filter_upwards [hF.open_u.mem_nhds hz.1] with x hx
        rw [partial_mul_dot (hF.diff2 x hx z.2 |>.differentiableAt (by norm_num))
          (differentiableAt_const (g z.2))]
        simp [coherentPartialDot]
      rw [hEq.fderiv_eq,fderiv_mul_const
        (partial_diff_of_C2_dot (hF.diff2 z.1 hz.1 z.2))]
    exact ((hg.comp continuous_snd).continuousOn.smul hF.continuous2x).congr
      (fun z hz=>he z hz)

def coherentTorusDerivativeCM_Dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u) (α:Fin 4) :
    C(CoherentTorusPairDot d,ℂ) :=
  ⟨fun t=>coherentDerivativeDot α (fun x=>F x t) p,
    smoothTorus_derivative_angle_cont_dot hF hp α⟩

theorem coherentTorusDerivativeCoeff_dot {d:ℕ} {F:XYDot→CoherentTorusPairDot d→ℂ}
    {u:Set XYDot} (hF:SmoothTorusFamilyDot F u) {p:XYDot} (hp:p∈u)
    (k:CoherentModePairDot d) (α:Fin 4) :
    coherentTorusCoeffDot (coherentTorusDerivativeCM_Dot hF hp α) k =
      coherentDerivativeDot α (fun x=>∫ t,F x t*conj (coherentPairPhaseDot k t)
        ∂coherentTorusPairMeasureDot d) p := by
  let g:=fun t:CoherentTorusPairDot d=>conj (coherentPairPhaseDot k t)
  have hg : Continuous g := Complex.continuous_conj.comp (coherentPairPhase_cont_dot k)
  have hh := smoothTorus_mul_angle_dot hF g hg
  rw [smoothTorus_derivative_integral_dot hh hp α]
  apply integral_congr_ae
  filter_upwards with t
  change coherentDerivativeDot α (fun x=>F x t) p*g t =
    coherentDerivativeDot α (fun x=>F x t*g t) p
  fin_cases α
  · rfl
  · change coherentPartialDot axisXDot (fun x=>F x t) p*g t = coherentPartialDot axisXDot (fun x=>F x t*g t) p
    unfold coherentPartialDot
    rw [fderiv_mul_const (hF.diff2 p hp t |>.differentiableAt (by norm_num))]
    simp [mul_comm]
  · change coherentPartialDot axisYDot (fun x=>F x t) p*g t = coherentPartialDot axisYDot (fun x=>F x t*g t) p
    unfold coherentPartialDot
    rw [fderiv_mul_const (hF.diff2 p hp t |>.differentiableAt (by norm_num))]
    simp [mul_comm]
  · have he : coherentPartialDot axisXDot (fun x=>F x t*g t) =ᶠ[𝓝 p]
        fun x=>coherentPartialDot axisXDot (fun y=>F y t) x*g t := by
      filter_upwards [hF.open_u.mem_nhds hp] with x hx
      rw [partial_mul_dot (hF.diff2 x hx t |>.differentiableAt (by norm_num)) (differentiableAt_const (g t))]
      simp [coherentPartialDot]
    change coherentPartialDot axisYDot (coherentPartialDot axisXDot (fun x=>F x t)) p*g t =
      coherentPartialDot axisYDot (coherentPartialDot axisXDot (fun x=>F x t*g t)) p
    unfold coherentPartialDot at *
    rw [he.fderiv_eq]
    change _ = coherentPartialDot axisYDot (fun x=>coherentPartialDot axisXDot (fun y=>F y t) x*g t) p
    rw [partial_mul_dot (partial_diff_of_C2_dot (hF.diff2 p hp t)) (differentiableAt_const (g t))]
    simp [coherentPartialDot]
    exact Or.inl rfl

#print axioms compactTorus_partial_integral_dot
#print axioms smoothTorus_mixed_integral_dot
#print axioms coherentTorusDerivativeCoeff_dot

end Wigner.SupplementPV
