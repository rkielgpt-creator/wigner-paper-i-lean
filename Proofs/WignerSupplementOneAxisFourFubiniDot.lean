module
public import WignerSupplementOneAxisCrossMomentDot
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! # Literal four-coordinate Fubini conversion

The normalized word determinant is on Fin 4→ℝ, whose canonical
volume is the product Lebesgue measure. The integrated operator
word is an iterated integral of four scalar variables. The
measure-preserving finite-coordinate equivalences connect them
exactly, with no hidden normalization or Jacobian. -/
noncomputable section
namespace Wigner.SupplementLine
open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev LineFourNested := ℝ×ℝ×ℝ×ℝ

def linePack4 (p:LineFourNested) : LineRawPoint :=
  ![p.1,p.2.1,p.2.2.1,p.2.2.2]

def linePack2Equiv : (ℝ×ℝ)≃ᵐ(Fin 2→ℝ) :=
  (MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℝ)).symm

def linePack3Equiv : (ℝ×ℝ×ℝ)≃ᵐ(Fin 3→ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr linePack2Equiv).trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm

def linePack4Equiv : LineFourNested≃ᵐLineRawPoint :=
  ((MeasurableEquiv.refl ℝ).prodCongr linePack3Equiv).trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ) 0).symm

theorem linePack4Equiv_apply_dot (p:LineFourNested) : linePack4Equiv p=linePack4 p := by
  ext i
  fin_cases i <;> rfl

theorem linePack2_preserves_dot : MeasurePreserving linePack2Equiv
    (volume:Measure (ℝ×ℝ)) (volume:Measure (Fin 2→ℝ)) :=
  (measurePreserving_piFinTwo (fun _:Fin 2=>(volume:Measure ℝ))).symm

theorem linePack3_preserves_dot : MeasurePreserving linePack3Equiv
    (volume:Measure (ℝ×ℝ×ℝ)) (volume:Measure (Fin 3→ℝ)) :=
  (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm.comp
    ((MeasurePreserving.id (volume:Measure ℝ)).prod linePack2_preserves_dot)

theorem linePack4_preserves_dot : MeasurePreserving linePack4Equiv
    (volume:Measure LineFourNested) (volume:Measure LineRawPoint) :=
  (volume_preserving_piFinSuccAbove (fun _:Fin 4=>ℝ) 0).symm.comp
    ((MeasurePreserving.id (volume:Measure ℝ)).prod linePack3_preserves_dot)

theorem lineFour_integral_iterated_dot {f:LineRawPoint→ℂ} (hf:Integrable f volume) :
    (∫ p,f p)=∫ x:ℝ,∫ y:ℝ,∫ z:ℝ,∫ w:ℝ,f ![x,y,z,w] := by
  have hI:=linePack4_preserves_dot.integrable_comp_emb linePack4Equiv.measurableEmbedding |>.mpr hf
  rw [←linePack4_preserves_dot.integral_comp']
  change (∫ p:LineFourNested,f (linePack4Equiv p))=_
  refine (integral_prod _ hI).trans ?_
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with x hx
  refine (integral_prod _ hx).trans ?_
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  refine (integral_prod _ hy).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with w
  exact congrArg f (linePack4Equiv_apply_dot (x,y,z,w))

/-- Move the fine scalar outside the four coarse variables with
the exact product measure. Both orders are legitimate for the
actual compact weighted moment. -/
theorem lineCrossMoment_fubini_dot {F:LineRawPoint×ℝ→ℂ}
    (hF:Integrable F (volume:Measure (LineRawPoint×ℝ))) :
    (∫ p:LineRawPoint,∫ z:ℝ,F (p,z))=
      ∫ z:ℝ,∫ p:LineRawPoint,F (p,z) := by
  rw [←integral_prod _ hF,integral_prod_symm _ hF]

theorem lineCrossMoment_product_integrable_dot
    {β γ:ℝ→ℂ} (hβ:Continuous β) (hγ:Continuous γ)
    (hb:∀ t,1/2≤|t|→β t=0) (hc:∀ t,1/2≤|t|→γ t=0)
    (flip inv:Bool) {F:LineRawPoint×ℝ→ℂ} (hF:Continuous F) :
    Integrable (fun p:LineRawPoint×ℝ=>
      lineWordAmplitude β flip p.1*lineSignedBump γ inv p.2*F p) volume := by
  let K:=Metric.closedBall (0:LineRawPoint) 1 ×ˢ Icc (-(1/2):ℝ) (1/2)
  have hK:IsCompact K:=(isCompact_closedBall _ _).prod isCompact_Icc
  have hC:Continuous (fun p:LineRawPoint×ℝ=>
      lineWordAmplitude β flip p.1*lineSignedBump γ inv p.2*F p):=by
    have h₀:Continuous (lineSignedBump β flip):=by cases flip <;> unfold lineSignedBump <;> simp <;> fun_prop
    have h₁:Continuous (lineSignedBump β (!flip)):=by cases flip <;> unfold lineSignedBump <;> simp <;> fun_prop
    have hγ':Continuous (lineSignedBump γ inv):=by cases inv <;> unfold lineSignedBump <;> simp <;> fun_prop
    unfold lineWordAmplitude
    fun_prop
  apply hC.integrable_of_hasCompactSupport
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  by_contra hn
  by_cases hp':‖p.1‖≤1
  · have hz:¬|p.2|≤1/2:=fun h=>hn ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hp',abs_le.mp h⟩
    exact hp (by dsimp only; rw [lineSignedBump_zero_dot γ inv (hc _ (lt_of_not_ge hz).le),mul_zero,zero_mul])
  · exact hp (by dsimp only; rw [lineWordAmplitude_support_dot hb flip (lt_of_not_ge hp'),zero_mul,zero_mul])

#print axioms linePack4Equiv_apply_dot
#print axioms linePack4_preserves_dot
#print axioms lineFour_integral_iterated_dot
#print axioms lineCrossMoment_fubini_dot
#print axioms lineCrossMoment_product_integrable_dot
end Wigner.SupplementLine
end
