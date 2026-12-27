module
public import WeylDefs
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

/-!
# Unit Jacobian for the center and difference variables
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap ENNReal

def kernelEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := kernelCoords
  invFun z := ((z.1+z.2)/2, z.2-z.1)
  left_inv z := by ext <;> simp [kernelCoords]
  right_inv z := by ext <;> simp [kernelCoords] <;> ring
  measurable_toFun := by change Measurable kernelCoords; unfold kernelCoords; fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × ℝ => ((z.1+z.2)/2, z.2-z.1))
    fun_prop

theorem kernelCoords_embedding : MeasurableEmbedding kernelCoords :=
  kernelEquiv.measurableEmbedding

theorem kernelCoords_surjective : Function.Surjective kernelCoords :=
  kernelEquiv.surjective

theorem kernelCoords_preserving : MeasurePreserving kernelCoords volume volume := by
  have hs : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1/2)) volume volume :=
    (MeasurePreserving.id volume).skew_product (g := fun t q : ℝ => q - t/2)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun t => (measurePreserving_sub_right volume (t/2)).map_eq)
  have hw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  convert (measurePreserving_prod_add (volume : Measure ℝ) volume).comp
    (hw.comp (hs.comp hw)) using 1
  funext z
  ext <;> simp [kernelCoords]
  ring

#print axioms kernelCoords_preserving
end Wigner.Walk
