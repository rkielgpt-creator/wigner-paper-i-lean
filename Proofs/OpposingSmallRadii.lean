module
public import OpposingLowScale

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β δ μ A r R l h s U V : ℝ}

/-- Select the bounds on the initial low time interval before shrinking
the output and detuning supports. The same bound controls the quadratic
coefficient and the two first derivatives. -/
structure InitialBounds (β δ μ A : ℝ) : Prop where
  band : Band β δ μ
  one : 1 ≤ A
  bounds : ∀ p ∈ disk δ, ∀ z ∈ times,
    |timeA β p z| ≤ A ∧ deriv (timeA β p) z ≤ A ∧ deriv (timeC β p) z ≤ A

theorem Band.initial_bounds (hb : Band β δ μ) : ∃ A, InitialBounds β δ μ A := by
  obtain ⟨B,_,hB⟩ := hb.alpha.value
  obtain ⟨C,_,hC⟩ := hb.alpha.der.value
  obtain ⟨D,_,hD⟩ := hb.gammaC.der.value
  let A := max (max 1 B) (max C D)
  have h₀ : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : B ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : D ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,hb,h₀,?_⟩
  intro p hp z hz
  have hb' : |timeA β p z| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB ⟨p,hp⟩ z hz
  have hc' : |deriv (timeA β p) z| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC ⟨p,hp⟩ z hz
  have hd' : |deriv (timeC β p) z| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD ⟨p,hp⟩ z hz
  exact ⟨hb'.trans h₁,(le_abs_self _).trans (hc'.trans h₂),
    (le_abs_self _).trans (hd'.trans h₃)⟩

/-- A neighborhood of the stationary time equation, normalized by total energy. -/
def nearTime (μ a c U V : ℝ) : Prop :=
  |1-a*U-c*V| ≤ min (1/2) (μ/2) * (1+U+V)

theorem nearTime.energy {a c : ℝ} (hn : nearTime μ a c U V)
    (hm : 0 < μ) (hA : 1 ≤ A) (ha : μ ≤ a) (hc : μ ≤ c)
    (ha' : a ≤ A) (hc' : c ≤ A) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    1/(2*A+1) ≤ U+V ∧ U+V ≤ 3/μ := by
  have ht := abs_le.mp hn
  have hw : 0 ≤ 1+U+V := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1/2 : ℝ) (μ/2)) hw
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) (μ/2))
    (by linarith : 0 ≤ U+V)
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < 2*A+1)]
    linarith only [ht.2,h₁,mul_le_mul_of_nonneg_right ha' hu,
      mul_le_mul_of_nonneg_right hc' hv]
  · rw [le_div_iff₀ hm]
    linarith only [ht.1,min_le_left (1/2 : ℝ) (μ/2),h₂,mul_le_mul_of_nonneg_right ha hu,
      mul_le_mul_of_nonneg_right hc hv]

theorem InitialBounds.energy (hb : InitialBounds β δ μ A) {p : Plane}
    (hp : p ∈ disk δ) {z : ℝ} (hz : z ∈ times)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hn : nearTime μ (deriv (timeA β p) z) (deriv (timeC β p) z) U V) :
    1/(2*A+1) ≤ U+V ∧ U+V ≤ 3/μ := by
  obtain ⟨ha,hc⟩ := hb.band.slopes_actual hp hz
  obtain ⟨_,ha',hc'⟩ := hb.bounds p hp z hz
  exact hn.energy hb.band.lower hb.one ha hc ha' hc' hu hv

#print axioms Band.initial_bounds
#print axioms InitialBounds.energy
end Flandrin.OpposingTemporal.Stationary.Low
