module
public import MoyalSpan

@[expose] public section

/-! Passage from the packet span to the whole physical Hilbert space.
The L² limit agrees with the actual matrix element by pointwise
continuity in the second argument. -/
noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Set
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}

theorem moyal_sq_on_span {F : PhysicalH d} (hf : F ∈ packetSpace d) (A : PhaseLp d)
    (ha : A =ᵐ[volume] coeffTransform F) :
    ‖A‖^2 = moyalFactor d * ‖F‖^2 := by
  rw [←phase_sq,←(packetSpace_gram hf hf).integral]
  exact integral_congr_ae (ha.mono fun _ he => congrArg (fun z : ℂ => ‖z‖^2) he)

theorem moyal_distance {F G : PhysicalH d} (hf : F ∈ packetSpace d) (hg : G ∈ packetSpace d)
    {A B : PhaseLp d} (ha : A =ᵐ[volume] coeffTransform F)
    (hb : B =ᵐ[volume] coeffTransform G) :
    dist A B = Real.sqrt (moyalFactor d) * dist F G := by
  have he : ⇑(A-B) =ᵐ[volume] coeffTransform (F-G) := by
    filter_upwards [ha,hb,Lp.coeFn_sub A B] with x h₁ h₂ h₃
    simp only [h₃,Pi.sub_apply,h₁,h₂,coeffTransform,inner_sub_right]
  have hs := moyal_sq_on_span ((packetSpace d).sub_mem hf hg) (A-B) he
  rw [dist_eq_norm,dist_eq_norm,←Real.sqrt_sq (norm_nonneg (A-B)),hs,
    Real.sqrt_mul (moyalFactor_pos d).le,Real.sqrt_sq (norm_nonneg _)]

theorem moyal_limit (F : PhysicalH d) :
    ∃ A : PhaseLp d, A =ᵐ[volume] coeffTransform F ∧ ‖A‖^2 = moyalFactor d * ‖F‖^2 := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp ((packet_span_dense d) F)
  have hπ : ∀ i, f i ∈ packetSpace d := hf
  let a : ℕ → PhaseLp d := fun i => (packetSpace_coeff (hπ i)).toLp _
  have ha (i : ℕ) : a i =ᵐ[volume] coeffTransform (f i) :=
    (packetSpace_coeff (hπ i)).coeFn_toLp
  have hc : CauchySeq a := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hh := (cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq).const_mul
      (Real.sqrt (moyalFactor d))
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun n =>
      (moyal_distance (hπ n.1) (hπ n.2) (ha n.1) (ha n.2)).symm)
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A,?_,?_⟩
  · obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
    filter_upwards [he,ae_all_iff.mpr ha] with s hs hs'
    have hl := (((innerSL ℂ (coherent s)).continuous.tendsto F).comp ht).comp hk.tendsto_atTop
    exact tendsto_nhds_unique_of_eventuallyEq hs hl (Eventually.of_forall fun i => hs' (k i))
  · exact tendsto_nhds_unique_of_eventuallyEq (hA.norm.pow 2)
      ((ht.norm.pow 2).const_mul _) (Eventually.of_forall fun n =>
        moyal_sq_on_span (hπ n) (a n) (ha n))

theorem coherent_moyal (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ F : PhysicalH d,
    (∫ s : Phase d, ‖⟪coherent s,F⟫‖^2) = c * ‖F‖^2 := by
  refine ⟨moyalFactor d,moyalFactor_pos d,?_⟩
  intro F
  obtain ⟨A,ha,hA⟩ := moyal_limit F
  rw [← hA,←phase_sq]
  exact integral_congr_ae (ha.mono fun _ he => congrArg (fun z : ℂ => ‖z‖^2) he.symm)

theorem coherent_integrable_sq (F : PhysicalH d) :
    Integrable (fun s : Phase d => ‖⟪coherent s,F⟫‖^2) := by
  obtain ⟨A,ha,_⟩ := moyal_limit F
  exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp A).aestronglyMeasurable).mp (Lp.memLp A)).congr
    (ha.mono fun _ he => congrArg (fun z : ℂ => ‖z‖^2) he)

#print axioms coherent_integrable_sq
#print axioms moyal_limit
#print axioms coherent_moyal
end Flandrin.Graph
