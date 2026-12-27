module
public import OpposingLowUniformPlateauDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
@[expose] public section

/-! A single common compact cutoff on the joint critical parameter
domain, equal to one on a neighborhood of the entire retained physical
compact set. This avoids a nonsmooth cutoff at the zero-scale
boundary (σ/q=0 etc.). Its support is inside the true open analytic
chart, and no derivative changes any actual retained physical amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology BigOperators

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem tube_compact_neighborhood_mask {K D:Set E} (hK:IsCompact K)
    (hD:IsOpen D) (hKD:K⊆D) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ):
    ∃ Ω:E→ℝ,ContDiff ℝ ∞ Ω ∧ HasCompactSupport Ω ∧ tsupport Ω⊆D ∧
      ∃ N:Set E,IsOpen N ∧ K⊆N ∧ EqOn Ω (fun _=>1) N:=by
  classical
  choose f hfS hfC hfD hfR hfx using
    (fun i:K=>exists_contDiff_tsupport_subset (n := ⊤) (hD.mem_nhds (hKD i.property)))
  let V:K→Set E:=fun i=>{x|1/2<f i x}
  have hV(i:K):IsOpen (V i):=isOpen_lt continuous_const (hfD i).continuous
  have hKV:K⊆⋃ i,V i:=by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change 1/2<f ⟨x,hx⟩ x
    rw [hfx]
    norm_num
  obtain ⟨t,ht⟩:=hK.elim_finite_subcover V hV hKV
  let S:E→ℝ:=fun x=>∑ i∈t,f i x
  have hNonneg(i:K)(x:E):0≤f i x:=(hfR i (mem_range_self x)).1
  have hS:ContDiff ℝ ∞ S:=by
    unfold S
    exact ContDiff.sum (fun i hi=>hfD i)
  have hSgt(x:E)(hx:x∈K):1/2<S x:=by
    obtain ⟨i,hi,hix⟩:=mem_iUnion₂.mp (ht hx)
    exact (show 1/2<f i x from hix).trans_le
      (Finset.single_le_sum (fun j hj=>hNonneg j x) hi)
  let Kb:Set E:=⋃ i∈t,tsupport (f i)
  have hKb:IsCompact Kb:=t.isCompact_biUnion (fun i hi=>hfC i)
  have hKbD:Kb⊆D:=by
    intro x hx
    obtain ⟨i,hi,hix⟩:=mem_iUnion₂.mp hx
    exact hfS i hix
  let Ω:E→ℝ:=fun x=>1-ζ (4*S x)
  have hΩ:ContDiff ℝ ∞ Ω:=contDiff_const.sub (hζ.smooth.comp (contDiff_const.mul hS))
  have hSupport:Function.support Ω⊆Kb:=by
    intro x hx
    by_contra hn
    have hzero(i:K)(hi:i∈t):f i x=0:=by
      by_contra h
      exact hn (mem_iUnion₂.mpr ⟨i,hi,subset_tsupport _ h⟩)
    have hSum:S x=0:=Finset.sum_eq_zero hzero
    apply hx
    unfold Ω
    rw [hSum,mul_zero,hζ.one 0 (by norm_num),sub_self]
  have hTS:tsupport Ω⊆Kb:=closure_minimal hSupport hKb.isClosed
  have hComp:HasCompactSupport Ω:=hKb.of_isClosed_subset isClosed_closure hTS
  let N:Set E:={x|1/2<S x}
  have hN:IsOpen N:=isOpen_lt continuous_const hS.continuous
  refine ⟨Ω,hΩ,hComp,hTS.trans hKbD,N,hN,(fun x hx=>hSgt x hx),?_⟩
  intro x hx
  have hx':1/2<S x:=hx
  have hpos:0<4*S x:=by linarith
  have hlt : 2 < |4*S x| := by rw [abs_of_pos hpos]; linarith
  unfold Ω
  rw [hζ.zero _ hlt,sub_zero]

#print axioms tube_compact_neighborhood_mask
end Wigner.Opposing.Tube
