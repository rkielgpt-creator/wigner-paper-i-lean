module
public import OvalNormalizedRamp
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-! A uniform, bounded holomorphic tube obtained from the normalized chord germs. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology Metric

def normalizedAngleTube (s : ℝ) : Set (ℂ × ℂ) :=
  {z : ℂ | |z.im| < s} ×ˢ thickening s (realSegment (-1) 1)

/-- Both the tube and its analytic bound are uniform in the real part of the angle. -/
theorem gluedChordFactor_uniformTube {C : ℝ → ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic C T)
    (hcover : ∀ t ∈ Icc 0 T, ∀ q ∈ Icc (-1:ℝ) 1,
      ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion C) :
    ∃ s ε : ℝ, 0 < s ∧ 0 ≤ ε ∧
      normalizedAngleTube s ⊆ normalizedPatchUnion C ∧
      ∀ p ∈ normalizedAngleTube s, ‖gluedChordFactor C p - 1‖ ≤ ε := by
  let E := (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) '' (Icc 0 T ×ˢ Icc (-1:ℝ) 1)
  have hE : IsCompact E :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hEn : E.Nonempty :=
    ((nonempty_Icc.mpr hT.le).prod (nonempty_Icc.mpr (by norm_num))).image _
  obtain ⟨s,hs,hsub⟩ := normalizedPatchUniformThickening hcover
  change cthickening s E ⊆ normalizedPatchUnion C at hsub
  have hcont : ContinuousOn (fun p => ‖gluedChordFactor C p - 1‖) (cthickening s E) :=
    ((gluedChordFactor_analytic C).continuousOn.mono hsub |>.sub continuousOn_const).norm
  obtain ⟨p,_,hmax⟩ := (hE.cthickening (r := s)).exists_isMaxOn
    (hEn.mono (self_subset_cthickening E)) hcont
  have H (x : ℂ × ℂ) (hx : x ∈ normalizedAngleTube s) :
      ∃ v ∈ cthickening s E,
        x ∈ normalizedPatchUnion C ∧ gluedChordFactor C x = gluedChordFactor C v := by
    obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hT x.1.re 0
    rw [zero_add] at hn
    let v : ℂ × ℂ := (x.1-((n • T:ℝ):ℂ),x.2)
    have hv : v.1.re ∈ Icc 0 T := by
      simpa [v] using Ico_subset_Icc_self hn
    obtain ⟨y,⟨q,hq,rfl⟩,hxy⟩ := mem_thickening_iff.mp hx.2
    have he : ((v.1.re:ℂ),(q:ℂ)) ∈ E := ⟨(v.1.re,q),⟨hv,hq⟩,rfl⟩
    have hd : dist v ((v.1.re:ℂ),(q:ℂ)) < s := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_,hxy⟩
      have hz : dist v.1 (v.1.re:ℂ) = |v.1.im| := by
        rw [dist_eq_norm]
        have heq : v.1-(v.1.re:ℂ) = (v.1.im:ℂ)*Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
        rw [heq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      rw [hz]
      simpa [v] using hx.1
    have hvE : v ∈ cthickening s E :=
      closedBall_subset_cthickening he s (mem_closedBall.mpr hd.le)
    obtain ⟨hu,heq⟩ := gluedChordFactor_periodic_on (hp.zsmul n) (hsub hvE)
    have hvx : (v.1+((n • T:ℝ):ℂ),v.2) = x := by simp [v]
    rw [hvx] at hu heq
    exact ⟨v,hvE,hu,heq⟩
  refine ⟨s, ‖gluedChordFactor C p - 1‖,hs,norm_nonneg _,?_,?_⟩
  · exact fun x hx => (H x hx).choose_spec.2.1
  · intro x hx
    obtain ⟨v,hv,_,heq⟩ := H x hx
    rw [heq]
    exact hmax hv

#print axioms gluedChordFactor_uniformTube
end Wigner.Oval
