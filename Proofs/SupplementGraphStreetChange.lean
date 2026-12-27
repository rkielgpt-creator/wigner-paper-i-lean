module
public import SupplementGraphStreetRescale

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}

variable {σ : ℝ}

def streetScale (s : Finset MaskIndex) (σ : ℝ) : MaskPoint s → MaskPoint s :=
  Prod.map id (Prod.map (fun t => σ*t) (fun t => σ*t))

theorem street_scale_map (s : Finset MaskIndex) (hs : 0 < σ) :
    Measure.map (streetScale s σ) (maskMeasure s) =
      ENNReal.ofReal (σ⁻¹*σ⁻¹) • maskMeasure s := by
  have hm : Measurable (fun t : ℝ => σ*t) := measurable_const.mul measurable_id
  rw [streetScale,maskMeasure,←Measure.map_prod_map _ _ measurable_id (hm.prodMap hm),
    Measure.map_id,← Measure.map_prod_map _ _ hm hm,Real.map_volume_mul_left hs.ne',
    abs_of_pos (inv_pos.mpr hs),Measure.prod_smul_right,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.prod_smul_right,smul_smul,
    ENNReal.ofReal_mul (by positivity)]

theorem street_scale_integral (s : Finset MaskIndex) (hs : 0 < σ) (F : MaskPoint s → ℂ) :
    (∫ p, F (streetScale s σ p) ∂maskMeasure s) =
      (σ⁻¹*σ⁻¹) • (∫ p, F p ∂maskMeasure s) := by
  have h : MeasurableEmbedding (fun t : ℝ => σ*t) :=
    (Homeomorph.smulOfNeZero σ hs.ne' : ℝ ≃ₜ ℝ).measurableEmbedding
  have hm : MeasurableEmbedding (streetScale s σ) := MeasurableEmbedding.id.prodMap (h.prodMap h)
  rw [← hm.integral_map,street_scale_map s hs,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

def shiftedIndex (n : ℕ) (p : MaskIndex) : MaskIndex := (n+p.1,n+p.1+p.2)
def streetArgs (q : MaskIndex) (z : ℝ × ℝ) := ((1/2:ℝ)^q.1*z.1,(1/2:ℝ)^q.2*z.2)

theorem shiftedIndex_injective (n : ℕ) : Function.Injective (shiftedIndex n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hh
  simp only [shiftedIndex,Prod.mk.injEq] at hh ⊢
  omega

theorem street_scale_args (n : ℕ) (σ : ℝ) (s : Finset MaskIndex) (p : MaskPoint s) :
    streetArgs (shiftedIndex n p.1) (streetScale s σ p).2 =
      maskArgs (σ*(1/2)^n) p.1 p.2 := by
  simp only [streetArgs,shiftedIndex,streetScale,Prod.map_snd,Prod.map_fst,
    maskArgs,scale,pow_add]
  congr 1 <;> ring

#print axioms street_scale_integral
end Flandrin.Graph
