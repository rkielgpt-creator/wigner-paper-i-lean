module
public import OpposingLowWide
public import WignerTubeTailNormAstra

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal

theorem retained_wide_support {e L R l c : ℝ} {p : ℝ × ℝ}
    (hR : 0 < R) (hl : 0 < l) (hc : 0 < c)
    (hp : p ∈ retainedQuadrant) (hm : retainedLowWide e L R l c p ≠ 0) :
    R⁻¹ < p.1 ∧ p.1 < 2*l ∧ c*p.1 < |p.2-center (shearB e) p.1| := by
  have ht := hp.1
  obtain ⟨ho,hr⟩ := mul_ne_zero_iff.mp hm
  obtain ⟨ha,_⟩ := mul_ne_zero_iff.mp ho
  obtain ⟨hb,hq⟩ := mul_ne_zero_iff.mp ha
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    apply hb
    rw [retainedTime,retained_cut_one,sub_self]
    rw [one_div,abs_of_pos (by positivity),div_le_one (by positivity)]
    exact h
  · by_contra! h
    apply hq
    apply retained_cut_zero
    rw [abs_of_pos (div_pos ht hl),le_div_iff₀ hl]
    exact h
  · by_contra! h
    apply hr
    rw [retainedRelativeCut,retained_cut_one,sub_self]
    rw [abs_div,abs_of_pos (mul_pos hc ht),div_le_one (mul_pos hc ht)]
    exact h

/-- On the large relative-detuning branch the flat displacement
from two is comparable to the displacement from the curved center. -/
theorem retained_wide_geometry {e L R l c : ℝ} {p : ℝ × ℝ}
    (hR : 0 < R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hp : p ∈ retainedQuadrant) (hm : retainedLowWide e L R l c p ≠ 0) :
    c*p.1/2 < |p.2-2| ∧ |tubeCoordinate e p| ≤ 2*|p.2-2| ∧
      |p.2-2| ≤ 2*|tubeCoordinate e p| := by
  obtain ⟨_,hu,hd⟩ := retained_wide_support hR hl hc hp hm
  have ht := hp.1
  have hb : 1 ≤ shearB e := le_add_of_nonneg_right (by positivity : 0 ≤ e^2/4)
  have hb0 := zero_le_one.trans hb
  have hz := (center_bounds hb ht.le).1
  have hquad : center (shearB e) p.1 - 2 ≤ shearB e*p.1^2 := by
    nlinarith only [center_sq (τ:=p.1) hb0,sq_nonneg (center (shearB e) p.1 - 2)]
  have hh : |center (shearB e) p.1 - 2| ≤ c*p.1/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    nlinarith only [hquad,mul_le_mul_of_nonneg_right hsmall ht.le,
      mul_le_mul_of_nonneg_right hu.le (mul_nonneg hb0 ht.le)]
  have h₁ := abs_sub_le p.2 (center (shearB e) p.1) 2
  have h₂ := abs_sub_le p.2 2 (center (shearB e) p.1)
  rw [abs_sub_comm 2] at h₂
  rw [tubeCoordinate,abs_of_pos hp.2]
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms retained_wide_support
#print axioms retained_wide_geometry
end Wigner.Opposing.Tube
