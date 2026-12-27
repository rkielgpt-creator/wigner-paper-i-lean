module
public import OpposingDefectPhase

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {ι : Type} {a b c d C U W g : ℝ} {A : ι → VAmplitude}
def zs := Icc (1/2:ℝ) 2

theorem extend_jets (N : ℕ)
    (hc : Control (nonresPanelDot a b c d) A)
    (hz : ∀ i (x : Physical), x ∉ basicBox a b c d → ∀ g, A i (x,g) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ U ∈ Icc c d, ∀ W ∈ Icc a b, ∀ g ∈ gBand,
      ∀ t ∈ times, ∀ n ≤ N, ‖iteratedDeriv n (fun z => A i ((W,z,U),g)) t‖ ≤ C := by
  let J := ι × ↥(Icc a b) × ↥(Icc c d) × ↥gBand
  have hg : IsCompact gBand := isCompact_Icc.of_isClosed_subset gBand_closed
    (fun _ hx => abs_le.mp hx.2)
  have hw := constant_compact zs isCompact_Icc (f:=fun j : J => (j.2.1:ℝ))
    (fun j => j.2.1.property)
  have hu := constant_compact zs isCompact_Icc (f:=fun j : J => (j.2.2.1:ℝ))
    (fun j => j.2.2.1.property)
  have hk := constant_compact zs hg (f:=fun j : J => (j.2.2.2:ℝ))
    (fun j => j.2.2.2.property)
  have hp := pair (pair hw (pair (Control.fixed J isCompact_Icc contDiff_id) hu)) hk
  have h := (hc.pre (fun j : J => j.1)).comp hp
    (fun j _ ht => ⟨⟨j.2.1.property,ht,j.2.2.1.property⟩,j.2.2.2.property⟩)
  obtain ⟨C,hC,ht⟩ := h.up N
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro i U hU W hW g hg t _ n hn
  by_cases hzt : t ∈ zs
  · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ht n hn (i,⟨W,hW⟩,⟨U,hU⟩,⟨g,hg⟩) t hzt
  have hzero : (fun z => A i ((W,z,U),g)) =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
    filter_upwards [(show IsClosed zs from isClosed_Icc).isOpen_compl.mem_nhds hzt] with z he
    exact hz i (W,z,U) (fun hm => he hm.2.1) g
  rw [hzero.iteratedDeriv_eq n]
  simpa using zero_le_one.trans hC

#print axioms extend_jets

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
