module
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
/-- A strict signed-mass excess on an intersection of closed supports survives
a finite subfamily. Positivity of the density is deliberately not required. -/
theorem finite_closed_cut_witness {X ι:Type*}[TopologicalSpace X][HereditarilyLindelofSpace X]
 [MeasurableSpace X][OpensMeasurableSpace X][Nonempty ι](μ:Measure X)
 (W:X→ℝ)(hW:Integrable W μ)(K:Set X)(E:ι→Set X)(closed:∀i,IsClosed (E i))
 (hKE:∀i,K⊆E i)(hsep:∀x,x∉K→∃i,x∉E i)(L:ℝ)(hl:L<∫x in K,W x ∂μ):
 ∃t:Finset ι,L<∫x in ⋂i∈t,E i,W x ∂μ:=by
 classical
 have cover:Kᶜ⊆⋃i,(E i)ᶜ:=by intro x hx;obtain ⟨i,hi⟩:=hsep x hx;exact mem_iUnion.mpr ⟨i,hi⟩
 obtain ⟨a,ha⟩:=(HereditarilyLindelofSpace.isLindelof Kᶜ).indexed_countable_subcover
  (fun i=>(E i)ᶜ) (fun i=>(closed i).isOpen_compl) cover
 let t:=fun n:ℕ=>(Finset.range (n+1)).image a
 let S:=fun n:ℕ=>⋂ i∈t n,E i
 have hs:∀n,IsClosed (S n):=fun n=>isClosed_iInter fun i=>isClosed_iInter fun _=>closed i
 have anti:Antitone S:=by
  intro i j hij x hx
  apply mem_iInter₂.mpr;intro b hb
  apply mem_iInter₂.mp hx b
  exact Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hij)) hb
 have eq:(⋂n,S n)=K:=by
  ext x;constructor
  · intro hx;by_contra h
    obtain ⟨n,hn⟩:=mem_iUnion.mp (ha h)
    exact hn (mem_iInter₂.mp (mem_iInter.mp hx n) (a n) (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩))
  · intro hx;apply mem_iInter.mpr;intro n;exact mem_iInter₂.mpr fun i _=>hKE i hx
 have ht:=Antitone.tendsto_setIntegral (fun n=>(hs n).measurableSet) anti hW.integrableOn
 rw [eq] at ht
 obtain ⟨n,hn⟩:=(ht.eventually (Ioi_mem_nhds hl)).exists
 exact ⟨t n,hn⟩
#print axioms finite_closed_cut_witness
end
end Flandrin