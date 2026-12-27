module
public import WignerSupplementOneAxisModeLiftDot
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # The literal strip amplitude has a harmless absolute remainder

Subtract its actual constant value at zero before the cancelling
dyadic estimate. This leaves a uniform O(|y|) error on the compact
parameter sphere with the author's exact normalized factor. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix Flandrin.Graph Flandrin.Graph.MatrixStreet Flandrin.InverseCutoff
open WignerPaperISteinStreet Set Filter MeasureTheory Complex Metric
open scoped Topology Matrix Real ContDiff

def lineAmplitudeZeroDot : ℂ := (2*(Real.pi:ℂ))⁻¹*(-Complex.I)

theorem lineAmplitude_zero_dot (d : ℕ) (e : ℝ) (u : ℝ×ℝ) (hu : u≠0) :
    lineAmplitude d e u 0=lineAmplitudeZeroDot := by
  unfold lineAmplitude lineAmplitudeZeroDot
  rw [stripAmplitude_zero (shearAxis_positive d e) (shearAxis d (-e)) hu]
  simp

/-- The same common neighborhood works for all compact parameters. -/
theorem lineMode_regular_uniform_dot (e : ℝ) :
    ∃ r : ℝ, 0<r ∧ ∀ u∈sphere (0:ℝ×ℝ) 1, ∀ y : ℝ, |y|≤r →
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det := by
  apply compact_tube (p:=fun z : (ℝ×ℝ)×ℝ=>
    IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) z.1 z.2).det)
    (isCompact_sphere _ _)
  intro u hu
  exact axis_regular 1 e (sphere_ne_zero hu)

theorem lineAmplitude_remainder_uniform_dot (d : ℕ) (e : ℝ) :
    ∃ r C : ℝ, 0<r ∧ 0≤C ∧ ∀ u∈sphere (0:ℝ×ℝ) 1,
      ∀ y : ℝ, |y|≤r →
        ‖lineAmplitude d e u y-lineAmplitudeZeroDot‖≤C*|y| := by
  let P := shearAxis d e
  let Q := shearAxis d (-e)
  let O : Set ((ℝ×ℝ)×ℝ) :=
    {p | p.1≠0 ∧ IsUnit (denominator P Q p.1 p.2).det}
  have hD : Continuous (fun p : (ℝ×ℝ)×ℝ=>(denominator P Q p.1 p.2).det) := by
    unfold denominator pencil mix
    fun_prop
  have hO : IsOpen O :=
    (isClosed_singleton.preimage continuous_fst).isOpen_compl.inter
      (Units.isOpen.preimage hD)
  let F : (ℝ×ℝ)×ℝ → ℂ := Function.uncurry (lineAmplitude d e)
  have hF : ContDiffOn ℝ ∞ F O := by
    intro p hp
    have h := stripAmplitude_smooth (shearAxis_positive d e) hp.1 hp.2
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p h)).contDiffWithinAt
  have hF' : ContDiffOn ℝ ∞ (fderiv ℝ F) O :=
    hF.fderiv_of_isOpen hO (by simp)
  obtain ⟨r,hr,hR⟩ := compact_tube (p:=fun z=>z∈O) (isCompact_sphere (0:ℝ×ℝ) 1)
    (fun u hu => hO.mem_nhds ⟨sphere_ne_zero hu,
      denominator_axis (shearAxis_positive d e) Q (sphere_ne_zero hu)⟩)
  let K := sphere (0:ℝ×ℝ) 1 ×ˢ Icc (-r) r
  have hK : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  have hKO : K⊆O := fun ⟨u,y⟩ h => hR u h.1 y (abs_le.mpr h.2)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hF'.continuousOn.mono hKO)
  let M := max C 0
  have hM : 0≤M := le_max_right _ _
  refine ⟨r,M,hr,hM,?_⟩
  intro u hu y hy
  let f := lineAmplitude d e u
  let D := fun t : ℝ=>fderiv ℝ F (u,t) ((0:ℝ×ℝ),1)
  have hd (t : ℝ) (ht : |t|≤r) : HasDerivAt f (D t) t := by
    have hg : HasDerivAt (fun s : ℝ=>(u,s)) ((0:ℝ×ℝ),1) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id' t)
    have hh := (hF.contDiffAt (hO.mem_nhds (hR u hu t ht))).differentiableAt (by simp)
    exact hh.hasFDerivAt.comp_hasDerivAt t hg
  have hb (t : ℝ) (ht : |t|≤r) : ‖D t‖≤M := by
    have hnorm := hC (u,t) (show (u,t)∈K from ⟨hu,abs_le.mp ht⟩)
    unfold D
    calc
      _≤‖fderiv ℝ F (u,t)‖*‖((0:ℝ×ℝ),(1:ℝ))‖ :=
        (fderiv ℝ F (u,t)).le_opNorm _
      _=‖fderiv ℝ F (u,t)‖ := by simp [Prod.norm_def]
      _≤C := hnorm
      _≤M := le_max_left _ _
  rw [←lineAmplitude_zero_dot d e u (sphere_ne_zero hu)]
  change ‖f y-f 0‖≤M*|y|
  by_cases hy0 : 0≤y
  · have hu' (t : ℝ) (ht : t∈Icc (0:ℝ) y) : |t|≤r := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (by simpa [abs_of_nonneg hy0] using hy)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=f) (f':=D) (a:=0) (b:=y)
      (fun s hs => (hd s (hu' s hs)).hasDerivWithinAt)
      (fun s hs => hb s (hu' s (Ico_subset_Icc_self hs))) y ⟨hy0,le_rfl⟩
    simpa [abs_of_nonneg hy0] using h
  · have hy' : y≤0 := le_of_not_ge hy0
    have hu' (t : ℝ) (ht : t∈Icc y (0:ℝ)) : |t|≤r := by
      rw [abs_of_nonpos ht.2]
      linarith only [ht.1,show -y≤r by simpa [abs_of_nonpos hy'] using hy]
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=f) (f':=D) (a:=y) (b:=0)
      (fun s hs => (hd s (hu' s hs)).hasDerivWithinAt)
      (fun s hs => hb s (hu' s (Ico_subset_Icc_self hs))) 0 ⟨hy',le_rfl⟩
    rw [norm_sub_rev]
    simpa [abs_of_nonpos hy'] using h

#print axioms lineAmplitude_zero_dot
#print axioms lineMode_regular_uniform_dot
#print axioms lineAmplitude_remainder_uniform_dot
end Wigner.SupplementLine
end
