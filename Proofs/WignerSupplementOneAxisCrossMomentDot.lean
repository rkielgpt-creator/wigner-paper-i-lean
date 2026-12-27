module
public import WignerSupplementOneAxisAtomDot
public import WignerSupplementOneAxisAmbientTestDot
public import WignerSupplementOneAxisPhysicalTranslationDot
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Literal normalized coarse-word / cancelling fine moment

All factors are determinant-one ambient elements by the actual
clamped curve, equal to the original physical factors on the
nonzero compact weights. Fine cancellation removes the unshifted
coarse word. The uniform translation estimate then bounds the
exact five-factor moment for any global bounded continuous test,
in particular every ambient L² matrix coefficient. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal InnerProductSpace ComplexConjugate

def lineUnitFactor (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) (y:ℝ) (inv:Bool) : LineAmbientUnit :=
  if inv then lineAmbientInv (lineActualCurveUnit e a ha hreg u y)
    else lineActualCurveUnit e a ha hreg u y

theorem lineUnitFactor_literal_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) (y:ℝ) (hy:|y|≤a) (inv:Bool) :
    (lineUnitFactor e a ha hreg u y inv).1=linePhysicalFactor e u.1 y inv := by
  cases inv
  · exact lineActualCurveUnit_literal_dot e a ha hreg u hy
  · simp only [lineUnitFactor,ite_true,lineAmbientInv_exact_dot,linePhysicalFactor]
    rw [lineActualCurveUnit_literal_dot e a ha hreg u hy]

theorem lineAmbientMul_continuous_dot :
    Continuous (fun p:LineAmbientUnit×LineAmbientUnit=>lineAmbientMul p.1 p.2) := by
  apply Continuous.subtype_mk
  unfold lineModeProduct
  fun_prop

theorem lineAmbientInv_continuous_dot : Continuous lineAmbientInv := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> fun_prop
  · fun_prop

theorem lineUnitFactor_continuous_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (inv:Bool) :
    Continuous (fun p:(sphere (0:ℝ×ℝ) 1)×ℝ=>lineUnitFactor e a ha hreg p.1 p.2 inv) := by
  cases inv
  · exact lineActualCurveUnit_continuous_dot e a ha hreg
  · exact lineAmbientInv_continuous_dot.comp (lineActualCurveUnit_continuous_dot e a ha hreg)

def lineUnitWord (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) (s:ℝ) (flip:Bool) (p:LineRawPoint) : LineAmbientUnit :=
  lineAmbientMul (lineAmbientMul (lineAmbientMul
    (lineUnitFactor e a ha hreg u (s*p 0) flip)
    (lineUnitFactor e a ha hreg u (s*p 1) (!flip)))
    (lineUnitFactor e a ha hreg u (s*p 2) flip))
    (lineUnitFactor e a ha hreg u (s*p 3) (!flip))

theorem lineUnitWord_literal_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) {s:ℝ} (hs:0≤s) (hsa:s≤a)
    (flip:Bool) {p:LineRawPoint} (hp:‖p‖≤1) :
    (lineUnitWord e a ha hreg u s flip p).1=linePhysicalWord e u.1 s flip p := by
  have h(i:Fin 4):|s*p i|≤a:=by
    rw [abs_mul,abs_of_nonneg hs,←Real.norm_eq_abs]
    exact (mul_le_of_le_one_right hs ((norm_le_pi_norm p i).trans hp)).trans hsa
  unfold lineUnitWord linePhysicalWord
  simp only [lineAmbientMul,lineUnitFactor_literal_dot e a ha hreg u _ (h _)]

theorem lineUnitWord_continuous_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (s:ℝ) (flip:Bool) :
    Continuous (fun p:(sphere (0:ℝ×ℝ) 1)×LineRawPoint=>lineUnitWord e a ha hreg p.1 s flip p.2) := by
  have h (i : Fin 4) (b : Bool) : Continuous
      (fun p:(sphere (0:ℝ×ℝ) 1)×LineRawPoint=>lineUnitFactor e a ha hreg p.1 (s*p.2 i) b) := by
    have hi : Continuous (fun p:(sphere (0:ℝ×ℝ) 1)×LineRawPoint => (p.1,s*p.2 i)) := by fun_prop
    have ht := (lineUnitFactor_continuous_dot e a ha hreg b).comp' hi
    exact ht
  have hm:=lineAmbientMul_continuous_dot
  have h01 := hm.comp' ((h 0 flip).prodMk (h 1 (!flip)))
  have h02 := hm.comp' (h01.prodMk (h 2 flip))
  have h03 := hm.comp' (h02.prodMk (h 3 (!flip)))
  unfold lineUnitWord
  exact h03

theorem lineWordAmplitude_compact_dot {β:ℝ→ℂ} (hβ:∀ t,1/2≤|t|→β t=0) (flip:Bool) :
    HasCompactSupport (lineWordAmplitude β flip) :=
  lineCompactSupport_of_ball_dot (fun _ hp=>lineWordAmplitude_support_dot hβ flip hp)

theorem lineSignedBump_integrable_dot {β:ℝ→ℂ} (hβ:Integrable β volume) (inv:Bool) :
    Integrable (lineSignedBump β inv) volume := by
  cases inv
  · exact hβ
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ

def lineCrossMoment (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) (s δ:ℝ) (flip inv:Bool)
    (β γ:ℝ→ℂ) (f:LineAmbient→ℂ) : ℂ :=
  ∫ z,lineSignedBump γ inv z*(∫ p,lineWordAmplitude β flip p*
    f (lineAmbientMul (lineUnitWord e a ha hreg u s flip p)
      (lineUnitFactor e a ha hreg u (s*δ*z) inv)).1)

set_option maxHeartbeats 350000 in
theorem lineCrossMoment_bound_dot (e:ℝ) (he:e≠0) :
    ∃ a lam₀ L C:ℝ,∃ ha:0<a,0<lam₀∧1≤L∧0≤C∧lam₀≤1∧
    ∃ hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det,
    ∀ u:sphere (0:ℝ×ℝ) 1,u.1.1≠0→u.1.2≠0→
    ∀ s:ℝ,0<s→s≤a→∀ flip inv:Bool,
    ∀ δ∈Icc (0:ℝ) 1,∀ lam:ℝ,0<lam→lam≤lam₀→L*δ≤lam^41→
    ∀ J:ℕ→ℝ,∀ ψ χ:ℝ→ℂ,StreetBump a J ψ→StreetBump a J χ→
    ∀ f:LineAmbient→ℂ,Continuous f→∀ M:ℝ,0≤M→(∀ g,‖f g‖≤M)→
      ‖lineCrossMoment e a ha.le hreg u s δ flip inv
        (lineNormalizedBump a ψ) (lineNormalizedBump a χ) f‖≤
        4*C*(lineBumpJetBound a J)^5*M*lam := by
  obtain ⟨a₀,lam₀,L,C,ha₀,hlam₀,hL,hC,hlam₁,hT⟩:=lineActualWordFine_translation_dot e he
  obtain ⟨r,hr,hR⟩:=lineMode_regular_uniform_dot e
  let a:=min a₀ r
  have ha:0<a:=lt_min ha₀ hr
  have hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det :=
    fun u hu t ht=>hR u hu t (ht.trans (min_le_right _ _))
  refine ⟨a,lam₀,L,C,ha,hlam₀,hL,hC,hlam₁,hreg,?_⟩
  intro u hu₀ hu₁ s hs hsa flip inv δ hδ lam hlam hlamlam hδlam J ψ χ hψ hχ f hf M hM hfB
  let Q:=lineBumpJetBound a J
  have hQ:1≤Q:=lineBumpJetBound_pos_dot a J
  let β:=lineNormalizedBump a ψ
  let γ:=lineNormalizedBump a χ
  let b:=lineWordAmplitude β flip
  let c:=lineSignedBump γ inv
  have hbS:∀ p,1<‖p‖→b p=0:=
    fun _ hp=>lineWordAmplitude_support_dot (fun t ht=>lineNormalizedBump_support_dot ha hψ ht) flip hp
  have hcS:∀ z,1/2≤|z|→c z=0:=
    fun z hz=>lineSignedBump_zero_dot γ inv (lineNormalizedBump_support_dot ha hχ hz)
  have hbC:ContDiff ℝ ∞ b:=lineWordAmplitude_smooth_dot β (lineNormalizedBump_smooth_dot hψ) flip
  have hcC:ContDiff ℝ ∞ c:=lineSignedBump_smooth_dot γ (lineNormalizedBump_smooth_dot hχ) inv
  have hbI:Integrable b volume:=hbC.continuous.integrable_of_hasCompactSupport
    (lineCompactSupport_of_ball_dot hbS)
  have hγI:Integrable γ volume:=(lineNormalizedBump_smooth_dot hχ).continuous.integrable_of_hasCompactSupport
    (lineNormalizedBump_hasCompactSupport_dot ha hχ)
  have hcI:Integrable c volume:=lineSignedBump_integrable_dot hγI inv
  have hc0:∫ z,c z=0:=lineSignedBump_cancel_dot hγI (lineNormalizedBump_cancel_dot hχ) inv
  let W:=lineUnitWord e a ha.le hreg u s flip
  let V:=fun z=>lineUnitFactor e a ha.le hreg u (s*δ*z) inv
  let I:=fun z=>∫ p,b p*f (lineAmbientMul (W p) (V z)).1
  let I₀:=∫ p,b p*f (W p).1
  have hiW := (lineUnitWord_continuous_dot e a ha.le hreg s flip).comp'
    (show Continuous (fun p:LineRawPoint => (u,p)) from by fun_prop)
  have hW:Continuous W := hiW
  have hiV := (lineUnitFactor_continuous_dot e a ha.le hreg inv).comp'
    (show Continuous (fun z:ℝ => (u,s*δ*z)) from by fun_prop)
  have hV:Continuous V := hiV
  have hI:Continuous I:=by
    apply continuous_of_dominated (F:=fun z p => b p*f (lineAmbientMul (W p) (V z)).1) (bound:=fun p=>‖b p‖*M)
    · intro z
      have hm := lineAmbientMul_continuous_dot.comp' (hW.prodMk (continuous_const (y:=V z)))
      have hc := hf.comp' (continuous_subtypeVal.comp' hm)
      exact (hbC.continuous.mul hc).aestronglyMeasurable
    · intro z
      exact Filter.Eventually.of_forall fun p=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hfB _) (norm_nonneg _)
    · exact hbI.norm.mul_const M
    · filter_upwards with p
      have hm := lineAmbientMul_continuous_dot.comp' ((continuous_const (y:=W p)).prodMk hV)
      have hc := hf.comp' (continuous_subtypeVal.comp' hm)
      exact continuous_const.mul hc
  have hbound(z:ℝ):‖I z‖≤(∫ p,‖b p‖)*M:=by
    apply (norm_integral_le_integral_norm _).trans
    rw [←integral_mul_const]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>norm_nonneg _)
      (hbI.norm.mul_const M) (Filter.Eventually.of_forall fun p=>by
        simp only [norm_mul];exact mul_le_mul_of_nonneg_left (hfB _) (norm_nonneg _))
  have hCI:Integrable (fun z=>c z*I z) volume:=by
    apply (hcI.norm.mul_const ((∫ p,‖b p‖)*M)).mono' (hcC.continuous.mul hI).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z=>by simp only [Pi.mul_apply,norm_mul];exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)
  have hCI₀:Integrable (fun z=>c z*I₀) volume:=hcI.mul_const I₀
  have hdiff(z:ℝ)(hz:|z|≤1):‖I z-I₀‖≤C*(4*Q^4)*M*lam:=by
    have hI' : I z=∫ p,b p*f (lineModeProduct (linePhysicalWord e u.1 s flip p)
      (linePhysicalFactor e u.1 (s*δ*z) inv)) := by
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp:‖p‖≤1
      · have hz':|s*δ*z|≤a:=by
          rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg hδ.1]
          exact ((mul_le_of_le_one_right (mul_nonneg hs.le hδ.1) hz).trans
            (mul_le_of_le_one_right hs.le hδ.2)).trans hsa
        simp only [I,W,V,lineAmbientMul,lineUnitWord_literal_dot e a ha.le hreg u hs.le hsa flip hp,
          lineUnitFactor_literal_dot e a ha.le hreg u _ hz' inv]
      · simp [hbS p (lt_of_not_ge hp)]
    have hI₀':I₀=∫ p,b p*f (linePhysicalWord e u.1 s flip p):=by
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp:‖p‖≤1
      · unfold W
        rw [lineUnitWord_literal_dot e a ha.le hreg u hs.le hsa flip hp]
      · simp [hbS p (lt_of_not_ge hp)]
    rw [hI',hI₀']
    apply hT u.1 u.2 hu₀ hu₁ s hs (hsa.trans (min_le_left _ _)) flip δ hδ lam hlam hlamlam hδlam z hz inv
      (4*Q^4) M (by positivity) hM b (hbC.of_le (by simp)) hbS
    · intro p
      exact (lineWordAmplitude_value_dot (by positivity) (lineNormalizedBump_value_dot ha hψ) flip p).trans
        (by nlinarith [pow_nonneg (show 0≤Q from by linarith) 4])
    · exact lineWordAmplitude_direction_dot hQ (lineNormalizedBump_smooth_dot hψ)
        (lineNormalizedBump_value_dot ha hψ) (lineNormalizedBump_deriv_dot ha hψ) flip
    · exact hf
    · exact hfB
  have he:lineCrossMoment e a ha.le hreg u s δ flip inv β γ f=∫ z,c z*(I z-I₀):=by
    change (∫ z,c z*I z)=_
    simp_rw [mul_sub]
    rw [integral_sub hCI hCI₀,integral_mul_const,hc0,zero_mul,sub_zero]
  rw [he]
  calc
    _≤∫ z,‖c z*(I z-I₀)‖:=norm_integral_le_integral_norm _
    _≤∫ z,‖c z‖*(C*(4*Q^4)*M*lam):=by
      apply integral_mono (by
        simp_rw [mul_sub]
        exact (hCI.sub hCI₀).norm) (hcI.norm.mul_const _)
      intro z
      simp only [norm_mul]
      by_cases hz:|z|≤1
      · exact mul_le_mul_of_nonneg_left (hdiff z hz) (norm_nonneg _)
      · rw [hcS z (by linarith [lt_of_not_ge hz]),norm_zero,zero_mul,zero_mul]
    _=(∫ z,‖c z‖)*(C*(4*Q^4)*M*lam):=integral_mul_const _ _
    _≤Q*(C*(4*Q^4)*M*lam):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp_rw [c,lineSignedBump_norm_dot]
      exact lineNormalizedBump_integral_norm_dot ha hχ
    _=_:=by ring

#print axioms lineUnitFactor_literal_dot
#print axioms lineUnitFactor_continuous_dot
#print axioms lineUnitWord_literal_dot
#print axioms lineUnitWord_continuous_dot
#print axioms lineCrossMoment_bound_dot
end Wigner.SupplementLine
end
