module
public import OpposingOffGap
public import WignerOpposingTubeArbitraryIBPDot
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

def model (p : Plane × ℝ) := p.1.1 + p.1.2 / √p.2

theorem model_smooth {p : Plane × ℝ} (hw : 0 < p.2) :
    ContDiffAt ℝ ∞ model p := by
  unfold model
  exact (contDiffAt_fst.fst).add (contDiffAt_fst.snd.div (contDiffAt_snd.sqrt hw.ne')
    (Real.sqrt_pos.mpr hw).ne')

/-- One smooth extension of all inverse phase velocities in the
off-frequency region, including every normalized Fourier variable. -/
theorem model_inverse {a b g : ℝ} (ha : 0 < a) (hg : 0 < g) (M : ℝ) :
    ∃ r : Plane × ℝ → ℂ, ContDiff ℝ ∞ r ∧
    ∀ p ∈ disk M, ∀ w ∈ Icc a b, g ≤ |model (p,w)| →
      r (p,w) * (model (p,w):ℂ) = 1 := by
  let S := disk M ×ˢ Icc a b
  let K := S ∩ (fun p => |model p|) ⁻¹' Ici g
  let D := {p : Plane × ℝ | 0 < p.2 ∧ model p ≠ 0}
  have hc : ContinuousOn model S := fun _ hp =>
    (model_smooth (ha.trans_le hp.2.1)).continuousAt.continuousWithinAt
  have hk : IsClosed K := hc.abs.preimage_isClosed_of_isClosed
    ((disk_compact M).isClosed.prod isClosed_Icc) isClosed_Ici
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [continuous_snd.continuousAt (lt_mem_nhds hx.1),
      (model_smooth hx.1).continuousAt.eventually_ne hx.2] with p hw hn
    exact ⟨hw,hn⟩
  have hkd : K ⊆ D := fun _ hp =>
    ⟨ha.trans_le hp.1.2.1,abs_pos.mp (hg.trans_le hp.2)⟩
  obtain ⟨V,hV,hKV,hVD⟩ := normal_exists_closure_subset hk ho hkd
  obtain ⟨χ,hχ,_,hsupp,hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) hV hk hKV
  let F (p : Plane × ℝ) := χ p * (model p)⁻¹
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ D
    · exact hχ.contDiffAt.mul ((model_smooth hp.1).inv hp.2)
    · have hp' : p ∈ (closure V)ᶜ := fun h => hp (hVD h)
      have he : F =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'] with x hx
        have hxV : x ∉ V := fun hv => hx (subset_closure hv)
        rw [← hsupp] at hxV
        simp [F,Function.notMem_support.mp hxV]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨fun p => (F p:ℂ),Complex.ofRealCLM.contDiff.comp hF,?_⟩
  intro p hp w hw h
  have hk' : (p,w) ∈ K := ⟨⟨hp,hw⟩,h⟩
  simp [F,(hχ1 (p,w)).mp hk', (hkd hk').2]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
