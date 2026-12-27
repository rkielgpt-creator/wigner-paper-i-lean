module
public import CompareBand
public import SupplementGraphLocal

@[expose] public section

/-! Extending chart functions outside the windows used for transfer.
No global multiplication law for the chosen section is required. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

theorem neighborhood_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Prop} {x : E} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ u : E → E, Continuous u ∧ (∀ y, P (u y)) ∧ u =ᶠ[𝓝 x] id := by
  obtain ⟨r,hr,hf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  let u := fun y => x + (r / max r ‖y-x‖) • (y-x)
  have hp (y : E) : 0 < max r ‖y-x‖ := lt_max_of_lt_left hr
  have hc : Continuous u := by
    unfold u
    have hn (y : E) : max r ‖y-x‖ ≠ 0 := (hp y).ne'
    fun_prop
  have hu (y : E) : u y ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm]
    unfold u
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hp y)),
      div_mul_eq_mul_div,div_le_iff₀ (hp y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  refine ⟨u,hc,fun y => hf (hu y),?_⟩
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  unfold u
  rw [max_eq_left hy,div_self hr.ne',one_smul,add_sub_cancel,id_eq]

def symChart (S : Mat d) := (1/2:ℝ) • (cayleyChart S + (cayleyChart S)ᵀ)

theorem symChart_symmetric (S : Mat d) : (symChart S).IsSymm := by
  unfold symChart
  apply IsSymm.smul
  rw [Matrix.IsSymm,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]

theorem symChart_eq {S : Mat d} (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hi : IsUnit (S+1).det) : symChart S = cayleyChart S := by
  rw [symChart,(cayleyChart_symmetric hi hs).eq,smul_add,←add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem symChart_cont {S : Mat d} (hi : IsUnit (S+1).det) : ContinuousAt symChart S := by
  have hu : ContinuousAt Ring.inverse (S+1) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hi
    rw [←hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  have hv : ContinuousAt (fun M : Mat d => (M+1)⁻¹) S := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hu.comp (f := fun M : Mat d => M+1) (x := S) (by fun_prop)
  have hc : ContinuousAt cayleyChart S :=
    ((continuousAt_const (y := -paperJ d)).mul
      (continuousAt_id.sub continuousAt_const)).mul hv
  exact (continuousAt_const (y := (1/2:ℝ))).smul
    (hc.add ((matTranspose d).continuous.continuousAt.comp hc))

theorem chart_section (hd : 0 < d) :
    ∃ U : Mat d → Lift d, (∀ v, Continuous (fun S => U S v)) ∧
      ∀ᶠ S in 𝓝 (1:Mat d), S ∈ Matrix.symplecticGroup (Fin d) ℝ → U S = chartLift S := by
  have hu : IsUnit (1+1 : Mat d) := by
    have h' : IsUnit ((1:ℝ)+1) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using h'.map (algebraMap ℝ (Mat d))
  have hc : ∀ᶠ S in 𝓝 (1:Mat d), IsUnit (S+1).det := by
    have ht : Continuous (fun S : Mat d => S+1) := by fun_prop
    exact ((ht.tendsto 1).eventually (Units.isOpen.eventually_mem hu)).mono
      fun S h => (Matrix.isUnit_iff_isUnit_det _).mp h
  have hs := symChart_cont hc.self_of_nhds
  have he : symChart (1 : Mat d) = 0 := by simp [symChart,cayleyChart]
  have hb : ContinuousAt (fun S : Mat d => 1 - paperJ d * symChart S) 1 :=
    continuousAt_const.sub (continuousAt_const.mul hs)
  have hv : ∀ᶠ S in 𝓝 (1:Mat d), IsUnit (1 - paperJ d * symChart S) :=
    hb.eventually (Units.isOpen.eventually_mem
      (show IsUnit (1-paperJ d * symChart 1) by simp [he]))
  obtain ⟨u,hu',ht,heq⟩ := neighborhood_retraction (hc.and hv)
  refine ⟨fun S => physical (symChart (u S)),?_,?_⟩
  · intro v
    apply continuous_iff_continuousAt.mpr
    intro S
    exact (lineBody hd).strong ((symChart_cont (ht S).1).comp hu'.continuousAt)
      (Eventually.of_forall fun y => symChart_symmetric (u y))
      ((Matrix.isUnit_iff_isUnit_det _).mp (ht S).2) v
  · filter_upwards [hc,heq] with S h₁ h₂
    intro h
    change u S = S at h₂
    rw [h₂,symChart_eq h h₁]
    rfl

#print axioms chart_section
end Flandrin.Graph
