module

public import WignerSupplementOneParameterActualIntrinsicSampleRankMeshCapDot
public import WignerSupplementActualSampledCommonPositiveReserveRepresentationDot
public import WignerSupplementActualSampledPositiveReserveLiteralWordDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- Expose the exact same deterministic finite mesh degree
already used in the prior held-family cap proof, before the
full physical word length and its actual analytic collar.
Preserve the very same actual held chart cover and frames
when choosing the sampling mesh. A positive cap can be chosen
after the actual field collar and before the sample mesh; in
particular cap=τ for the actual enlarged-frame physical slot
normalization. No independent second choice of chart cover,
ordinary jet cap or frame family is made. The source31 commutator
and source29 true held data still provide every actual rank input. -/
theorem oneParamActualHeldFamily_intrinsicFixedMeshDegree_cap_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C e) K)
    (J : ℕ→ℝ) (T r cap : ℝ) (hr : 0<r) (hcap : 0<cap) (hJ : ∀ k,0≤J k)
    (hFrame : ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
      ∃ F : oneParamWordPointFrameDot (A.chart p) δ u,
        Nonempty (OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r)) :
    let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
    ∃ h c : ℝ,
      0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤r/2 ∧ h*((N+1:ℕ):ℝ)≤cap ∧ 0<c ∧
      ∀ u∈K,∃ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
        ∃ (F : oneParamWordPointFrameDot (A.chart p) δ u)
          (P : OneParamActualLineHeldFrameDataDot C e g (A.chart p) δ u F J T r),
          c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
            (fun _ : Bool=>fun t=>Ring.inverse (P.R t))
            (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (A.chart p) δ u F t) h) := by
  classical
  let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
  let I := {p : K // p∈A.selected}×Fin (m+1)
  let H := min 1 (min ((r/2)/((N+1:ℕ):ℝ)) (cap/((N+1:ℕ):ℝ)))
  have hH : 0<H := lt_min one_pos (lt_min (div_pos (div_pos hr zero_lt_two) (by positivity)) (div_pos hcap (by positivity)))
  let Good (i : I) (h c : ℝ) : Prop :=
    ∀ s : OneParamIntrinsicHeldRankCaseDot C e g (A.chart i.1.1) K J T r i.2.val,
      let F := oneParamIntrinsicHeldRankCaseDataDot C e g (A.chart i.1.1) K J T r i.2.val hg s
      c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
        (fun _ : Bool=>F.U) (fun _ : Bool=>fun t=>t • F.v t) h)
  have hCase (i : I) : ∃ h₀ : ℝ,0<h₀ ∧ ∀ h,0<h→h≤h₀→∃ c : ℝ,0<c ∧ Good i h c := by
    have hdeg (k : (A.chart i.1.1).table.indices) : oneParamBracketWordDegreeDot k.1≤N :=
      (Finset.le_sup (f:=oneParamBracketWordDegreeDot) k.property).trans
        (Finset.le_sup (f:=fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot) i.1.property)
    obtain ⟨h₀,hh₀,_,_,hc⟩ := oneParamActualHeldRankCase_forAllSmallSteps_dot C e g
      (A.chart i.1.1) K J T r i.2.val hg hJ hr N hdeg
    exact ⟨h₀,hh₀,hc⟩
  have hMono (i : I) (h c c' : ℝ) (hle : c'≤c) (hc : Good i h c) : Good i h c' :=
    fun s=>hle.trans (hc s)
  obtain ⟨h,c,hh,hhH,hc,hGood⟩ := oneParamFiniteCases_common_positive_mesh_bound_dot H hH Good hCase hMono
  have hh₁ : h≤1 := hhH.trans (min_le_left _ _)
  have hhR : h*((N+1:ℕ):ℝ)≤r/2 :=
    (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp
      (hhH.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhCap : h*((N+1:ℕ):ℝ)≤cap :=
    (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp
      (hhH.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨h,c,hh,hh₁,hhR,hhCap,hc,?_⟩
  intro u hu
  obtain ⟨p,hp,hF⟩ := hFrame u hu
  refine ⟨p,hp,?_⟩
  intro δ hδ
  obtain ⟨F,⟨P⟩⟩ := hF δ hδ
  let d := oneParamWordPointRankDot (A.chart p) δ u
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  let i : I := (⟨p,hp⟩,⟨d,Nat.lt_succ_of_le hd⟩)
  let s : OneParamIntrinsicHeldRankCaseDot C e g (A.chart p) K J T r d :=
    ⟨u,hu,δ,F,P,rfl⟩
  refine ⟨F,P,?_⟩
  have hOut := hGood i s
  change c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N)
    (fun _ : Bool=>fun t=>Ring.inverse (P.R t))
    (fun _ : Bool=>fun t=>t • oneParamNormalizedBodyInFrameDot (A.chart p) δ u F t) h)
  exact hOut

/-- The exact literal letter count of a sampled column is
independent of the real mesh value. -/
theorem sampledIntrinsicColumnLiteral_length_independent_dot {d N : ℕ}
    (h h' : ℝ) (k : PureAxisColumnDot d N) :
    (sampledColumnLiteralLettersDot h k).length=(sampledColumnLiteralLettersDot h' k).length := by
  simp [sampledColumnLiteralLettersDot]

theorem sampledIntrinsicCommonLiteral_length_independent_dot {d N : ℕ}
    (h h' : ℝ) :
    (sampledCommonLiteralLettersDot (d:=d) (N:=N) h).length=
      (sampledCommonLiteralLettersDot (d:=d) (N:=N) h').length := by
  let w := (Finset.univ : Finset (PureAxisColumnDot d N)).toList
  change (w.flatMap (sampledColumnLiteralLettersDot h)).length=
    (w.flatMap (sampledColumnLiteralLettersDot h')).length
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [List.flatMap_cons,List.length_append,ih,sampledIntrinsicColumnLiteral_length_independent_dot h h' k]

/-- The simultaneous actual reserve depth is fixed using the
finite set of numerical ranks ≤ ambient m and the already
declared finite original word mesh degree N. This expression
contains no real mesh, selected parameter, scale or frame. -/
def oneParamIntrinsicCommonReserveExponentDot (m N : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (m+1))).sup (fun d=>
    (sampledCommonLiteralLettersDot (d:=d.val) (N:=N) 0).length)+1

def oneParamIntrinsicCommonReserveCountDot (m N : ℕ) : ℕ :=
  2^(oneParamIntrinsicCommonReserveExponentDot m N)-1

theorem oneParamIntrinsicCommonReserveCount_pos_dot (m N : ℕ) :
    0<oneParamIntrinsicCommonReserveCountDot m N := by
  unfold oneParamIntrinsicCommonReserveCountDot oneParamIntrinsicCommonReserveExponentDot
  rw [pow_succ]
  have h : 0<2^((Finset.univ : Finset (Fin (m+1))).sup (fun d=>
    (sampledCommonLiteralLettersDot (d:=d.val) (N:=N) 0).length)) := by positivity
  omega

theorem oneParamIntrinsicCommonReserveCount_large_dot {d m N : ℕ}
    (hd : d≤m) (h : ℝ) :
    (sampledCommonLiteralLettersDot (d:=d) (N:=N) h).length≤
      oneParamIntrinsicCommonReserveCountDot m N := by
  let i : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  let f := fun j : Fin (m+1)=>(sampledCommonLiteralLettersDot (d:=j.val) (N:=N) 0).length
  let L := (Finset.univ : Finset (Fin (m+1))).sup f
  have hLe : (sampledCommonLiteralLettersDot (d:=d) (N:=N) 0).length≤L :=
    Finset.le_sup (f:=f) (Finset.mem_univ i)
  calc
    _ = (sampledCommonLiteralLettersDot (d:=d) (N:=N) 0).length :=
      sampledIntrinsicCommonLiteral_length_independent_dot h 0
    _ ≤ L := hLe
    _ ≤ 2^(L+1)-1 := sampled_reserve_pow2_minus_one_large_dot L
    _ = _ := rfl

#print axioms sampledIntrinsicColumnLiteral_length_independent_dot
#print axioms sampledIntrinsicCommonLiteral_length_independent_dot
#print axioms oneParamIntrinsicCommonReserveCount_pos_dot
#print axioms oneParamIntrinsicCommonReserveCount_large_dot

#print axioms oneParamActualHeldFamily_intrinsicFixedMeshDegree_cap_dot

end Wigner.Supplement51.Parametric
