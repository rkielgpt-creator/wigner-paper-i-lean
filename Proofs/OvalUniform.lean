module
public import OvalIntegrable
public import OvalDistance

@[expose] public section

/-! Uniform full angular charge from the exterior envelope and Radon equality.
The same trimming scale works at all exterior points. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory

def ovalDist (K : Set ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  Metric.infDist (lineProjection t z) (lineProjection t '' K)

theorem oval_uniform_charge {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {χ : ℝ → ℝ} (hm : Measurable χ) (hc : ∀ u, χ u ∈ Set.Icc (0:ℝ) 1)
    (hc' : ∀ u, 2 ≤ u → χ u = 1)
    {α : ℝ → ℝ → ℝ} {b : ℂ → ℝ}
    (hdata : ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      let a := fun t => α t (lineProjection t z)
      Measurable a ∧ (∀ t, 0 ≤ a t) ∧ Function.Periodic a (2*π) ∧
      (∀ t, 0 < ovalDist K z t → a t ≤ A + B * (√(ovalDist K z t))⁻¹) ∧
      (∀ t, ovalDist K z t = 0 → a t = 0) ∧
      (∫ t in (0:ℝ)..2*π, a t)/(2*π) + b z = 1) :
    ∃ η : ℝ, 0 < η ∧ η < ρ/4 ∧ ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, χ (ovalDist K z t / η) *
          (α t (lineProjection t z) - 1/4))/(2*π) + b z ≥ 1/2 := by
  obtain ⟨η,hη,hηρ,hsmall⟩ := exists_oval_trim_scale hρ A B
  refine ⟨η,hη,hηρ,?_⟩
  filter_upwards [hdata] with z hz
  intro hd
  obtain ⟨ha,hp,hper,hs,hi,he⟩ := hz hd
  have hdist : ovalDist K z = ovalExcess K z :=
    funext fun t => (ovalExcess_eq_dist hK hne hconv z t).symm
  rw [hdist] at hs hi ⊢
  exact oval_charge_of_measurable hK hne hconv hρ hd hη hA hB hsmall
    ha hp hper hs hi hm hc hc' he

#print axioms oval_uniform_charge
end Wigner.Fock
