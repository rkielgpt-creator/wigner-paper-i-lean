module

public import WignerSupplementOneParameterActualIndexedFrozenHeldFamilyDot
public import WignerSupplementOneParameterActualIntrinsicCanonicalPositiveGramDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

/-- A finite relabeling of the original selected pure words changes
only their index type. All actual fields, their derivative caps,
the normalized commutator and the radial recurrence remain literally
the same. The chosen basis words are mapped to their original labels
in the common finite tag set. -/
def oneParamIntrinsicSampleRankData_relabel_dot
    {Q Q' : Type*} {m n : ℕ} {w : Q→OneParamBracketWordDot}
    (w' : Q'→OneParamBracketWordDot) (f : Q→Q')
    (hf : ∀ q,w' (f q)=w q) {J : ℕ→ℝ} {r : ℝ}
    (D : OneParamIntrinsicSampleRankDataDot m n w J r) :
    OneParamIntrinsicSampleRankDataDot m n w' J r where
  v := D.v
  U := D.U
  B := D.B
  v_smooth := D.v_smooth
  U_smooth := D.U_smooth
  v_jets := D.v_jets
  U_jets := D.U_jets
  commutator := D.commutator
  radial_rec := D.radial_rec
  selected := by
    intro j
    obtain ⟨q,hq⟩ := D.selected j
    exact ⟨f q,by rw [hf q]; exact hq⟩

section Indexed

variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)
  (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)

/-- Literal same-held-frame cases, grouped ONLY by the finite original
chart label and its numerical generated dimension. The original
parameter, frame and true held data stay in the case; no regularity
of a moving frame is required. -/
structure OneParamIndexedIntrinsicHeldRankCaseDot (i : I) (d : ℕ) where
  u : K
  tag_eq : P.tag u=i
  δ : ℝ
  F : oneParamWordPointFrameDot (P.chart u) δ 0
  data : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.val)
    (P.chart u) δ 0 F P.J P.T P.r
  rank_eq : oneParamWordPointRankDot (P.chart u) δ 0=d

/-- Same held data, transported only along the equality of its
finite original word labels and numerical coordinate dimension. The
label map sends each selected word to itself; all analytic/norm
data furnished by the actual held frame are unchanged. -/
def oneParamIndexedIntrinsicHeldRankCaseDataDot
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (i : I) (d : ℕ) (s : OneParamIndexedIntrinsicHeldRankCaseDot C e g K P i d) :
    OneParamIntrinsicSampleRankDataDot m d
      (fun k : P.words i=>k.1) P.J P.r := by
  let Q := (P.chart s.u).table.indices
  let f : Q→P.words i := fun k=>⟨k.1,by
    rw [←s.tag_eq,←P.selected_eq s.u]
    exact k.property⟩
  let D := oneParamHeldFrame_intrinsicSampleRankDataDot C e
    (oneParamFreezeActualFamilyDot g s.u.val) (P.chart s.u) s.δ 0 s.F P.J P.T P.r s.data
    (Set.univ : Set ℝ) (oneParamFreezeActualFamily_analytic_dot C K g hg s.u.val s.u.property)
    (Set.mem_univ _)
  let E' := oneParamIntrinsicSampleRankData_relabel_dot
    (fun k : P.words i=>k.1) f (fun _=>rfl) D
  exact cast (congrArg (fun n=>OneParamIntrinsicSampleRankDataDot m n
    (fun k : P.words i=>k.1) P.J P.r) s.rank_eq) E'

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
omit [FiniteDimensional ℝ X] in
/-- A single literal finite chart/rank case of arbitrary-dimensional
original parameters. The same finite word set and genuine held
jets produce a positive sampled Gram lower bound at every
sufficiently small positive mesh, without any compact chart-frame
derivative or assumption of constant rank. -/
theorem oneParamIndexedIntrinsicHeldRankCase_forAllSmallSteps_dot
    (hg : PaperAnalyticGroupFamilyDot C K g) (i : I) (d : ℕ) :
    ∃ h₀ : ℝ,0<h₀ ∧ h₀≤1 ∧ h₀*((P.meshDegree+1:ℕ):ℝ)≤P.r/2 ∧
      ∀ h : ℝ,0<h→h≤h₀→∃ c : ℝ,0<c ∧
        ∀ s : OneParamIndexedIntrinsicHeldRankCaseDot C e g K P i d,
          let D := oneParamIndexedIntrinsicHeldRankCaseDataDot C e g K P hg i d s
          c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=P.meshDegree)
            (fun _ : Bool=>D.U) (fun _ : Bool=>fun t=>t • D.v t) h) := by
  classical
  have hdeg (k : P.words i) : oneParamBracketWordDegreeDot k.1≤P.meshDegree :=
    (Finset.le_sup (f:=oneParamBracketWordDegreeDot) k.property).trans
      (Finset.le_sup (f:=fun j=>(P.words j).sup oneParamBracketWordDegreeDot)
        (Finset.mem_univ i))
  exact oneParamIntrinsicSampleRankData_forAllSmallSteps_dot
    (fun k : P.words i=>k.1) P.J P.jet_nonnegative P.r P.radius_pos
    (oneParamIndexedIntrinsicHeldRankCaseDataDot C e g K P hg i d) hdeg

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
omit [FiniteDimensional ℝ X] in
/-- The actual fixed global finite mesh degree is selected from the
finite original tags BEFORE the positive physical clock cap. One
positive mesh and Gram lower bound work simultaneously for every
original parameter, every scale, and every valid SAME held frame
and its actual data, including generated rank zero. No per-parameter
choice of analytic constants or extra rank assertion is made. -/
theorem oneParamIndexedActualHeldFamily_intrinsicFixedMeshDegree_cap_dot
    (hg : PaperAnalyticGroupFamilyDot C K g) (cap : ℝ) (hcap : 0<cap) :
    ∃ h c : ℝ,0<h ∧ h≤1 ∧ h*((P.meshDegree+1:ℕ):ℝ)≤P.r/2 ∧
      h*((P.meshDegree+1:ℕ):ℝ)≤cap ∧ 0<c ∧
      ∀ (u : K) (δ : ℝ) (F : oneParamWordPointFrameDot (P.chart u) δ 0)
        (D : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.val)
          (P.chart u) δ 0 F P.J P.T P.r),
        c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=P.meshDegree)
          (fun _ : Bool=>fun t=>Ring.inverse (D.R t))
          (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F t) h) := by
  classical
  let N := P.meshDegree
  let H := min 1 (min ((P.r/2)/((N+1:ℕ):ℝ)) (cap/((N+1:ℕ):ℝ)))
  have hH : 0<H := lt_min one_pos
    (lt_min (div_pos (div_pos P.radius_pos zero_lt_two) (by positivity)) (div_pos hcap (by positivity)))
  let Good (i : I×Fin (m+1)) (h c : ℝ) : Prop :=
    ∀ s : OneParamIndexedIntrinsicHeldRankCaseDot C e g K P i.1 i.2.val,
      let D := oneParamIndexedIntrinsicHeldRankCaseDataDot C e g K P hg i.1 i.2.val s
      c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
        (fun _ : Bool=>D.U) (fun _ : Bool=>fun t=>t • D.v t) h)
  have hCase (i : I×Fin (m+1)) : ∃ h₀ : ℝ,0<h₀ ∧
      ∀ h,0<h→h≤h₀→∃ c : ℝ,0<c ∧ Good i h c := by
    obtain ⟨h₀,hh₀,_,_,hc⟩ :=
      oneParamIndexedIntrinsicHeldRankCase_forAllSmallSteps_dot C e g K P hg i.1 i.2.val
    exact ⟨h₀,hh₀,hc⟩
  have hMono (i : I×Fin (m+1)) (h c c' : ℝ) (hle : c'≤c) (hc : Good i h c) :
      Good i h c' := fun s=>hle.trans (hc s)
  obtain ⟨h,c,hh,hhH,hc,hGood⟩ :=
    oneParamFiniteCases_common_positive_mesh_bound_dot H hH Good hCase hMono
  have hh₁ : h≤1 := hhH.trans (min_le_left _ _)
  have hhR : h*((N+1:ℕ):ℝ)≤P.r/2 :=
    (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp
      (hhH.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhCap : h*((N+1:ℕ):ℝ)≤cap :=
    (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp
      (hhH.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨h,c,hh,hh₁,hhR,hhCap,hc,?_⟩
  intro u δ F D
  let d := oneParamWordPointRankDot (P.chart u) δ 0
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (P.chart u) δ 0)
  let i : I×Fin (m+1) := (P.tag u,⟨d,Nat.lt_succ_of_le hd⟩)
  let s : OneParamIndexedIntrinsicHeldRankCaseDot C e g K P i.1 d :=
    ⟨u,rfl,δ,F,D,rfl⟩
  have hOut := hGood i s
  change c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
    (fun _ : Bool=>fun t=>Ring.inverse (D.R t))
    (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F t) h) at hOut
  exact hOut

end Indexed

#check oneParamIntrinsicSampleRankData_relabel_dot
#print axioms oneParamIntrinsicSampleRankData_relabel_dot
#check oneParamIndexedIntrinsicHeldRankCaseDataDot
#print axioms oneParamIndexedIntrinsicHeldRankCaseDataDot
#check oneParamIndexedIntrinsicHeldRankCase_forAllSmallSteps_dot
#print axioms oneParamIndexedIntrinsicHeldRankCase_forAllSmallSteps_dot
#check oneParamIndexedActualHeldFamily_intrinsicFixedMeshDegree_cap_dot
#print axioms oneParamIndexedActualHeldFamily_intrinsicFixedMeshDegree_cap_dot
end Wigner.Supplement51.Parametric
