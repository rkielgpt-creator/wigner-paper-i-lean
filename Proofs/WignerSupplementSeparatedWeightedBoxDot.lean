module
public import WignerSupplementSeparatedAxisFTCDot
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! Actual vector-valued double Bochner integral estimate for one
separated dyadic box. The two surviving axis terms retain the *scalar*
oscillatory integrals, not absolute L¹ mass in both variables.
The mixed term gains the two first moments. Integrability is deduced
from actual majorants and measurability rather than assuming an
operator-norm estimate for an unevaluated integral. -/
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace Wigner.SupplementPV

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def axisMomentDot (μ:Measure ℝ) (a:ℝ→ℂ) : ℝ :=
  ∫ u,|u| * ‖a u‖ ∂μ

def axisScalarFactorDot (μ:Measure ℝ) (a:ℝ→ℂ) : ℝ :=
  ‖∫ u,a u ∂μ‖

theorem axisMoment_nonneg_dot (μ:Measure ℝ) (a:ℝ→ℂ) :
    0≤axisMomentDot μ a :=
  integral_nonneg (fun _=>mul_nonneg (abs_nonneg _) (norm_nonneg _))

theorem axisScalarFactor_nonneg_dot (μ:Measure ℝ) (a:ℝ→ℂ) :
    0≤axisScalarFactorDot μ a := norm_nonneg _

theorem weighted_axis_integrable_bound_dot (μ:Measure ℝ) (a:ℝ→ℂ) (X:ℝ→E) (A:ℝ)
    (ha:Integrable (fun u=>|u| * ‖a u‖) μ)
    (hXm:AEStronglyMeasurable (fun u=>a u • X u) μ)
    (hX:∀ᵐ u∂μ,‖X u‖≤A*|u|) :
    Integrable (fun u=>a u • X u) μ ∧
      ‖∫ u,a u • X u ∂μ‖≤A*axisMomentDot μ a := by
  have hi:Integrable (fun u=>A*(|u| * ‖a u‖)) μ:=ha.const_mul A
  have hb:∀ᵐ u∂μ,‖a u • X u‖≤A*(|u| * ‖a u‖) := by
    filter_upwards [hX] with u hu
    rw [norm_smul]
    calc
      _ ≤ ‖a u‖*(A*|u|) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hi.mono' hXm hb,?_⟩
  calc
    _ ≤ ∫ u,A*(|u| * ‖a u‖) ∂μ := norm_integral_le_of_norm_le hi hb
    _ = _ := by rw [axisMomentDot,integral_const_mul]

theorem weighted_mixed_integrable_bound_dot (μ ν:Measure ℝ) [SFinite μ] [SFinite ν]
    (a b:ℝ→ℂ) (M:ℝ×ℝ→E) (D:ℝ)
    (ha:Integrable (fun u=>|u| * ‖a u‖) μ) (hb:Integrable (fun v=>|v| * ‖b v‖) ν)
    (hMm:AEStronglyMeasurable (fun p=>(a p.1*b p.2) • M p) (μ.prod ν))
    (hM:∀ᵐ p∂μ.prod ν,‖M p‖≤D*|p.1| * |p.2|) :
    Integrable (fun p=>(a p.1*b p.2) • M p) (μ.prod ν) ∧
      ‖∫ p,(a p.1*b p.2) • M p ∂μ.prod ν‖≤D*axisMomentDot μ a*axisMomentDot ν b := by
  have hi:Integrable (fun p:ℝ×ℝ=>D*((|p.1| * ‖a p.1‖)*(|p.2| * ‖b p.2‖))) (μ.prod ν) :=
    (ha.mul_prod hb).const_mul D
  have hh:∀ᵐ p∂μ.prod ν,‖(a p.1*b p.2) • M p‖≤
      D*((|p.1| * ‖a p.1‖)*(|p.2| * ‖b p.2‖)) := by
    filter_upwards [hM] with p hp
    rw [norm_smul,norm_mul]
    calc
      _ ≤ (‖a p.1‖*‖b p.2‖)*(D*|p.1| * |p.2|) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  refine ⟨hi.mono' hMm hh,?_⟩
  calc
    _ ≤ ∫ p:ℝ×ℝ,D*((|p.1| * ‖a p.1‖)*(|p.2| * ‖b p.2‖)) ∂μ.prod ν :=
      norm_integral_le_of_norm_le hi hh
    _ = _ := by
      rw [integral_const_mul,integral_prod_mul (fun t => |t| * ‖a t‖) (fun t => |t| * ‖b t‖),axisMomentDot,axisMomentDot,mul_assoc]

def separatedWeightedBoxDot (μ ν:Measure ℝ) (a b:ℝ→ℂ) (F:ℝ×ℝ→E) : E :=
  ∫ p,(a p.1*b p.2) • F p ∂μ.prod ν

/-- Exact separated-box estimate. F=M+X+Y; the origin term has
vanished because different actual energy bands are orthogonal.
A,B,D are the three pointwise scaled FTC gains. -/
theorem separatedWeightedBox_bound_dot (μ ν:Measure ℝ) [SFinite μ] [SFinite ν]
    (a b:ℝ→ℂ) (F M:ℝ×ℝ→E) (X Y:ℝ→E) (A B D:ℝ)
    (hF:∀ p,F p=M p+X p.1+Y p.2)
    (ha:Integrable a μ) (hb:Integrable b ν)
    (ham:Integrable (fun u=>|u| * ‖a u‖) μ)
    (hbm:Integrable (fun v=>|v| * ‖b v‖) ν)
    (hXm:AEStronglyMeasurable (fun u=>a u • X u) μ)
    (hYm:AEStronglyMeasurable (fun v=>b v • Y v) ν)
    (hMm:AEStronglyMeasurable (fun p=>(a p.1*b p.2) • M p) (μ.prod ν))
    (hX:∀ᵐ u∂μ,‖X u‖≤A*|u|)
    (hY:∀ᵐ v∂ν,‖Y v‖≤B*|v|)
    (hM:∀ᵐ p∂μ.prod ν,‖M p‖≤D*|p.1| * |p.2|) :
    ‖separatedWeightedBoxDot μ ν a b F‖≤
      D*axisMomentDot μ a*axisMomentDot ν b+
      A*axisMomentDot μ a*axisScalarFactorDot ν b+
      B*axisMomentDot ν b*axisScalarFactorDot μ a := by
  obtain ⟨hXi,hXb⟩:=weighted_axis_integrable_bound_dot μ a X A ham hXm hX
  obtain ⟨hYi,hYb⟩:=weighted_axis_integrable_bound_dot ν b Y B hbm hYm hY
  obtain ⟨hMi,hMb⟩:=weighted_mixed_integrable_bound_dot μ ν a b M D ham hbm hMm hM
  let m:ℝ×ℝ→E:=fun p=>(a p.1*b p.2) • M p
  let x:ℝ×ℝ→E:=fun p=>b p.2 • (a p.1 • X p.1)
  let y:ℝ×ℝ→E:=fun p=>a p.1 • (b p.2 • Y p.2)
  have hxi:Integrable x (μ.prod ν):=(hb.smul_prod hXi).swap
  have hyi:Integrable y (μ.prod ν):=ha.smul_prod hYi
  have hmi:Integrable m (μ.prod ν):=hMi
  have he (p:ℝ×ℝ) : (a p.1*b p.2) • F p=m p+x p+y p := by
    rw [hF p,smul_add,smul_add]
    dsimp only [m,x,y]
    rw [smul_smul,smul_smul,mul_comm (b p.2) (a p.1)]
  have hxint : (∫ p,x p ∂μ.prod ν)=(∫ v,b v ∂ν) • ∫ u,a u • X u ∂μ := by
    unfold x
    rw [←integral_prod_swap (fun p:ℝ×ℝ=>b p.2 • (a p.1 • X p.1))]
    exact integral_prod_smul b (fun u=>a u • X u)
  have hyint : (∫ p,y p ∂μ.prod ν)=(∫ u,a u ∂μ) • ∫ v,b v • Y v ∂ν :=
    integral_prod_smul a (fun v=>b v • Y v)
  have hxbound : ‖∫ p,x p ∂μ.prod ν‖≤A*axisMomentDot μ a*axisScalarFactorDot ν b := by
    rw [hxint,norm_smul,axisScalarFactorDot,mul_comm (A*axisMomentDot μ a)]
    exact mul_le_mul_of_nonneg_left hXb (norm_nonneg _)
  have hybound : ‖∫ p,y p ∂μ.prod ν‖≤B*axisMomentDot ν b*axisScalarFactorDot μ a := by
    rw [hyint,norm_smul,axisScalarFactorDot,mul_comm (B*axisMomentDot ν b)]
    exact mul_le_mul_of_nonneg_left hYb (norm_nonneg _)
  unfold separatedWeightedBoxDot
  simp_rw [he]
  rw [integral_add (f:=fun p => m p+x p) (hmi.add hxi) hyi,integral_add hmi hxi]
  calc
    _ ≤ ‖∫ p,m p ∂μ.prod ν‖+‖∫ p,x p ∂μ.prod ν‖+‖∫ p,y p ∂μ.prod ν‖ := by
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add hMb hxbound) hybound

#print axioms axisMoment_nonneg_dot
#print axioms axisScalarFactor_nonneg_dot
#print axioms weighted_axis_integrable_bound_dot
#print axioms weighted_mixed_integrable_bound_dot
#print axioms separatedWeightedBox_bound_dot
end Wigner.SupplementPV

