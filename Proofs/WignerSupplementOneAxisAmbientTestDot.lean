module
public import WignerSupplementOneAxisAmbientRightDot

@[expose] public section

/-! # Actual L² matrix coefficients as global bounded continuous tests

On the positive determinant open set, retract the ambient matrix
to determinant one by dividing by sqrt(det). Multiply by a
positive determinant cutoff vanishing for det≤1/2 and equal to
one at det=1. This gives a globally continuous coefficient test
with exact same bound ‖v‖‖w‖ and no assumed smoothness of L²
vectors or derivative of the representation. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Filter Set Real
open Metric
open scoped Topology
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ENNReal InnerProductSpace ComplexConjugate

abbrev LinePositiveDet := {G : LineAmbient // 0<G.1.det}

def lineAmbientRetract (g:LinePositiveDet) : LineAmbientUnit :=
  ⟨((Real.sqrt g.1.1.det)⁻¹ • g.1.1,g.1.2),by
    change (((Real.sqrt g.1.1.det)⁻¹:ℝ) • g.1.1).det=1
    rw [Matrix.det_smul,Fintype.card_fin,inv_pow,Real.sq_sqrt g.2.le,inv_mul_cancel₀ g.2.ne']⟩

theorem lineAmbientRetract_continuous_dot : Continuous lineAmbientRetract := by
  apply Continuous.subtype_mk
  let f:LinePositiveDet→ℝ:=fun g=>g.1.1.det
  have hf:Continuous f:=by unfold f;fun_prop
  have hs:Continuous (fun g:LinePositiveDet=>(Real.sqrt (f g))⁻¹):=
    Continuous.inv₀ (Real.continuous_sqrt.comp hf)
      (fun g=>(Real.sqrt_pos.2 g.2).ne')
  exact (hs.smul (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

theorem lineAmbientRetract_unit_dot (g:LineAmbientUnit) :
    lineAmbientRetract ⟨g.1,by rw [g.2];exact one_pos⟩=g := by
  apply Subtype.ext
  simp [lineAmbientRetract,g.2]

def lineAmbientTest (v w:LineAmbientH) (g:LineAmbient) : ℂ :=
  if hg:0<g.1.det then
    (smoothTransition (2*g.1.det-1):ℂ)*
      ⟪v,lineAmbientRightCLM (lineAmbientRetract ⟨g,hg⟩) w⟫_ℂ
  else 0

theorem lineAmbientTest_unit_dot (v w:LineAmbientH) (g:LineAmbientUnit) :
    lineAmbientTest v w g.1=⟪v,lineAmbientRightCLM g w⟫_ℂ := by
  unfold lineAmbientTest
  rw [dif_pos (by rw [g.2];exact one_pos),lineAmbientRetract_unit_dot,g.2]
  simp [smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤2-1)]

theorem lineAmbientTest_bound_dot (v w:LineAmbientH) (g:LineAmbient) :
    ‖lineAmbientTest v w g‖≤‖v‖*‖w‖ := by
  unfold lineAmbientTest
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (smoothTransition.nonneg _)]
    calc
      _≤‖⟪v,lineAmbientRightCLM (lineAmbientRetract ⟨g,by assumption⟩) w⟫_ℂ‖:=
        mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)
      _≤‖v‖*‖lineAmbientRightCLM _ w‖:=norm_inner_le_norm _ _
      _=_:=by rw [lineAmbientRightCLM_norm_apply_dot]
  · simp; positivity

theorem lineAmbientTest_zero_dot (v w:LineAmbientH) {g:LineAmbient} (hg:g.1.det≤1/2) :
    lineAmbientTest v w g=0 := by
  unfold lineAmbientTest
  split
  · rw [smoothTransition.zero_of_nonpos (by linarith),Complex.ofReal_zero,zero_mul]
  · rfl

theorem lineAmbientTest_continuous_dot (v w:LineAmbientH) : Continuous (lineAmbientTest v w) := by
  let O : Set LineAmbient:={g|0<g.1.det}
  have hdet:Continuous (fun g:LineAmbient=>g.1.det):=by fun_prop
  have hO:IsOpen O:=isOpen_lt continuous_const hdet
  have hc:ContinuousOn (lineAmbientTest v w) O:=by
    rw [continuousOn_iff_continuous_restrict]
    have he : (fun g:LinePositiveDet=>lineAmbientTest v w g.1)=
        (fun g:LinePositiveDet=>(smoothTransition (2*g.1.1.det-1):ℂ)*
          ⟪v,lineAmbientRightCLM (lineAmbientRetract g) w⟫_ℂ) := by
      funext g
      rw [lineAmbientTest,dif_pos g.2]
    change Continuous (fun g:LinePositiveDet=>lineAmbientTest v w g.1)
    rw [he]
    have hT:Continuous (fun g:LinePositiveDet=>smoothTransition (2*g.1.1.det-1)):=
      smoothTransition.continuous.comp (by fun_prop)
    have hU:Continuous (fun g:LinePositiveDet=>lineAmbientRightCLM (lineAmbientRetract g) w):=
      (lineAmbientRightCLM_continuous_dot w).comp lineAmbientRetract_continuous_dot
    exact (Complex.continuous_ofReal.comp hT).mul (continuous_const.inner hU)
  apply continuous_iff_continuousAt.mpr
  intro g
  by_cases hg:0<g.1.det
  · exact hc.continuousAt (hO.mem_nhds hg)
  · have hzero:lineAmbientTest v w g=0:=lineAmbientTest_zero_dot v w (by linarith [le_of_not_gt hg])
    have he:(lineAmbientTest v w)=ᶠ[𝓝 g] (fun _=>0) := by
      filter_upwards [hdet.continuousAt.eventually (isOpen_Iio.mem_nhds
        (show g.1.det<1/2 from by linarith [le_of_not_gt hg]))] with G hG
      exact lineAmbientTest_zero_dot v w hG.le
    exact continuousAt_const.congr he.symm

/-- All actual curve arguments are inside a fixed regular tube.
Clamp only outside that tube to make a globally continuous
determinant-one curve with the literal action on the support. -/
def lineTimeClamp (a t:ℝ) := max (-a) (min a t)

theorem lineTimeClamp_small_dot {a t:ℝ} (ha:0≤a) : |lineTimeClamp a t|≤a := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem lineTimeClamp_eq_dot {a t:ℝ} (ht:|t|≤a) : lineTimeClamp a t=t := by
  unfold lineTimeClamp
  rw [min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]

def lineActualCurveUnit (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) (t:ℝ) : LineAmbientUnit :=
  ⟨(modeLift e u.1 (lineTimeClamp a t),lineTimeClamp a t),
    modeLift_det (sphere_ne_zero u.2) (hreg u.1 u.2 _ (lineTimeClamp_small_dot ha))⟩

theorem lineActualCurveUnit_literal_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det)
    (u:sphere (0:ℝ×ℝ) 1) {t:ℝ} (ht:|t|≤a) :
    (lineActualCurveUnit e a ha hreg u t).1=(modeLift e u.1 t,t) := by
  simp [lineActualCurveUnit,lineTimeClamp_eq_dot ht]

theorem lineActualCurveUnit_continuous_dot (e a:ℝ) (ha:0≤a)
    (hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det) :
    Continuous (fun p:(sphere (0:ℝ×ℝ) 1)×ℝ=>lineActualCurveUnit e a ha hreg p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_iff_continuousAt.mpr
    intro p
    have hA:=modeLift_analytic (sphere_ne_zero p.1.2)
      (hreg p.1.1 p.1.2 _ (lineTimeClamp_small_dot (t:=p.2) ha))
    have hc : ContinuousAt (fun q : (sphere (0:ℝ×ℝ) 1) × ℝ => (q.1.1, lineTimeClamp a q.2)) p := by unfold lineTimeClamp; fun_prop
    have hC := ContinuousAt.comp (f:=fun q : (sphere (0:ℝ×ℝ) 1) × ℝ => (q.1.1, lineTimeClamp a q.2)) hA.continuousAt hc
    exact hC
  · unfold lineTimeClamp
    fun_prop

#print axioms lineAmbientRetract_continuous_dot
#print axioms lineAmbientRetract_unit_dot
#print axioms lineAmbientTest_unit_dot
#print axioms lineAmbientTest_bound_dot
#print axioms lineAmbientTest_continuous_dot
#print axioms lineTimeClamp_small_dot
#print axioms lineActualCurveUnit_literal_dot
#print axioms lineActualCurveUnit_continuous_dot
end Wigner.SupplementLine
end
