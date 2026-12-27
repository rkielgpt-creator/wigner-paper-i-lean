module
public import WignerSupplementGeneralRectangularLocalAnalyticColumnsDot
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! A compact smooth extension for the actual ambient moving
word map. The compact set may be the true time interval times
the parameter cube, not a larger enclosing ball. A finite
cover by genuine bump plateaus gives a single cutoff equal to
one near the compact set and supported inside its open collar.
All germ derivatives of the vector-valued map are preserved.
This is a smooth extension only, not a geometric realization. -/
noncomputable section
namespace WignerPaperISteinStreet
open Set Metric Filter
open scoped Topology ContDiff BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A single smooth cutoff for an arbitrary compact subset
of an open finite-dimensional normed-space domain. Its support
lies in the same open domain, and the value-one assertion is
an actual neighborhood equality at every compact point. -/
theorem generalCompactSmoothCutoff_dot (K U : Set E) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) :
    ∃ B : E→ℝ,ContDiff ℝ 1 B ∧ tsupport B⊆U ∧
      ∀ x∈K,B=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
  classical
  have hlocal (x : K) : ∃ b : ContDiffBump (x:E), closedBall (x:E) b.rOut⊆U := by
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU x.property))
    let b : ContDiffBump (x:E) :=
      { rIn := r/4
        rOut := r/2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    refine ⟨b,?_⟩
    intro y hy
    apply hrU
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by dsimp [b]; linarith))
  choose b hb using hlocal
  let V : K→Set E := fun x=>ball (x:E) (b x).rIn
  have hV : K⊆⋃ x,V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V (fun _=>isOpen_ball) hV
  let C : Set E := ⋃ x∈T,closedBall (x:E) (b x).rOut
  have hC : IsClosed C := isClosed_biUnion_finset (fun _ _=>isClosed_closedBall)
  have hCU : C⊆U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,hxi⟩ := mem_iUnion.mp hi
    exact hb i hxi
  let B : E→ℝ := fun y=>1-∏ x∈T,(1-b x y)
  have hB : ContDiff ℝ 1 B :=
    contDiff_const.sub (contDiff_prod (fun i _=>contDiff_const.sub (b i).contDiff))
  have hZero (y : E) (hy : y∉C) : B y=0 := by
    have hEach (i : K) (hi : i∈T) : b i y=0 := by
      have hyi : y∉closedBall (i:E) (b i).rOut :=
        fun h=>hy (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h⟩⟩)
      exact (b i).zero_of_le_dist (lt_of_not_ge (fun h=>hyi (Metric.mem_closedBall.mpr h))).le
    have hp : (∏ i∈T,(1-b i y))=1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [hEach i hi,sub_zero]
    simp only [B,hp,sub_self]
  have hSupport : Function.support B⊆C := by
    intro y hy
    by_contra hyC
    exact hy (hZero y hyC)
  have hSupp : tsupport B⊆U := (closure_minimal hSupport hC).trans hCU
  refine ⟨B,hB,hSupp,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hiT,hxi⟩ := mem_iUnion.mp hi
  have hxBall : x∈ball (i:E) (b i).rIn := hxi
  filter_upwards [isOpen_ball.mem_nhds hxBall] with y hy
  have hp : (∏ j∈T,(1-b j y))=0 :=
    Finset.prod_eq_zero hiT (by rw [(b i).one_of_mem_closedBall (ball_subset_closedBall hy),sub_self])
  simp only [B,hp,sub_zero]

/-- The actual vector-valued map on its open collar has a global
C¹ extension agreeing as germs at every point of the compact
set. In particular, its true Fréchet derivative is unchanged,
with no bound or smoothness premise on the decoder. -/
theorem generalCompactLocalContDiffOne_extend_dot (K U : Set E) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) (f : E→F) (hf : ContDiffOn ℝ 1 f U) :
    ∃ f' : E→F,ContDiff ℝ 1 f' ∧
      (∀ x∈K,f'=ᶠ[𝓝 x]f) ∧
      (∀ x∈K,f' x=f x) ∧
      (∀ x∈K,fderiv ℝ f' x=fderiv ℝ f x) := by
  obtain ⟨B,hB,hSupp,hOne⟩ := generalCompactSmoothCutoff_dot K U hK hU hKU
  let f' : E→F := fun x=>B x•f x
  have hs : ContDiff ℝ 1 f' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈U
    · exact hB.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxS : x∈(tsupport B)ᶜ := fun hy=>hx (hSupp hy)
      have hZero : f'=ᶠ[𝓝 x](fun _=>(0:F)) := by
        filter_upwards [(isClosed_tsupport B).isOpen_compl.mem_nhds hxS] with y hy
        have hBy : B y=0 := by
          by_contra hn
          exact hy (subset_tsupport B hn)
        simp only [f',hBy,zero_smul]
      exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E=>(0:F)) x).congr_of_eventuallyEq hZero
  have hGerm (x : E) (hx : x∈K) : f'=ᶠ[𝓝 x]f := by
    filter_upwards [hOne x hx] with y hy
    simp only [f',hy,one_smul]
  exact ⟨f',hs,hGerm,fun x hx=>(hGerm x hx).self_of_nhds,
    fun x hx=>(hGerm x hx).fderiv_eq⟩

#print axioms generalCompactSmoothCutoff_dot
#print axioms generalCompactLocalContDiffOne_extend_dot

end WignerPaperISteinStreet
