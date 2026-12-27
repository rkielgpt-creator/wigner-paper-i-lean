module
public import CompareWindow
public import SupplementGraphLift

@[expose] public section

/-! Local Lipschitz control on the common graph, obtained along
straight lines in the Cayley chart. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d} {L P Q : Mat d}

def LineBody (hd : 0 < d) : Prop :=
  ∀ (P Q : Mat d) (t y : ℝ), P.IsSymm → Q.IsSymm →
    IsUnit (1-paperJ d * mix P Q t y).det →
      BodyAt hd (fun x => physical (mix P Q x y)) (coeffC P Q t y) (coeffG P Q t y) t

def bodyScale (L : Mat d) :=
  ‖((1 - paperJ d * L)⁻¹)ᵀ‖ * ‖(1 - paperJ d * L)⁻¹‖

theorem body_bound (P L : Mat d) : ‖body P L‖ ≤ bodyScale L * ‖P‖ := by
  unfold body bodyScale
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans_eq ?_)
  rw [norm_neg]
  ring

theorem bodyScale_cont (h : IsUnit (1 - paperJ d * L).det) : ContinuousAt bodyScale L := by
  let g := fun A : Mat d => 1 - paperJ d * A
  have hg : Continuous g := by unfold g;fun_prop
  have hi : ContinuousAt Ring.inverse (g L) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr h
    change ContinuousAt Ring.inverse (1 - paperJ d * L)
    rw [←hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  have ht : ContinuousAt (fun A => (g A)⁻¹) L := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hi.comp hg.continuousAt
  exact ((matTranspose d).continuous.continuousAt.comp ht).norm.mul ht.norm

theorem chart_ball (h : IsUnit (1 - paperJ d * L).det) :
    ∃ r K : ℝ, 0 < r ∧ ∀ A ∈ ball L r, IsUnit (1-paperJ d * A).det ∧ bodyScale A ≤ K := by
  have ht : Continuous (fun A : Mat d => 1 - paperJ d * A) := by fun_prop
  have hu : ∀ᶠ A in 𝓝 L, IsUnit (1-paperJ d * A) :=
    (ht.tendsto L).eventually (Units.isOpen.eventually_mem ((Matrix.isUnit_iff_isUnit_det _).mpr h))
  have hb : ∀ᶠ A in 𝓝 L, bodyScale A < bodyScale L + 1 :=
    (bodyScale_cont h).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hu.and hb)
  exact ⟨r,_,hr,fun A ha => ⟨(Matrix.isUnit_iff_isUnit_det _).mp (he (mem_ball.mp ha)).1,
    (he (mem_ball.mp ha)).2.le⟩⟩

theorem LineBody.lipschitz (h : LineBody hd) (hi : IsUnit (1-paperJ d * L).det)
    (v : FockH d) :
    ∃ r C : ℝ, 0 < r ∧ ∀ A ∈ ball L r, ∀ B ∈ ball L r, A.IsSymm → B.IsSymm →
      ‖physical A (embed hd v) - physical B (embed hd v)‖ ≤ C * ‖A-B‖ := by
  obtain ⟨r,K,hr,hb⟩ := chart_ball hi
  let M := graphMapNorm (D := Mat d) (H := FockH d →L[ℝ] PhysicalH d) (symbol hd)
  refine ⟨r,M*K*‖v‖,hr,?_⟩
  intro A ha B hb' hA hB
  let P := A-B
  let U := fun t => physical (mix P B t 1)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      IsUnit (1-paperJ d * mix P B t 1).det ∧ bodyScale (mix P B t 1) ≤ K := by
    apply hb
    rw [mix,one_smul,add_comm]
    exact (convex_ball L r).add_smul_sub_mem hb' ha ht
  have hd' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    (h P B t 1 (hA.sub hB) hB (he t ht).1).deriv v
  have hb₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖Complex.I • U t (symbol hd (coeffG P B t 1) v)‖ ≤ M*K*‖v‖*‖A-B‖ := by
    have hm : ‖coeffG P B t 1‖ ≤ K * ‖P‖ :=
      (body_bound _ _).trans (mul_le_mul_of_nonneg_right (he t ht).2 (norm_nonneg _))
    rw [norm_smul,Complex.norm_I,one_mul,LinearIsometryEquiv.norm_map]
    refine ((symbol hd _).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right (graphMapBound (symbol hd) _ hm) (norm_nonneg _)).trans_eq ?_)
    change M*(K*‖P‖)*‖v‖ = M*K*‖v‖*‖P‖
    ring
  have hh : ‖U 1 (embed hd v) - U 0 (embed hd v)‖ ≤ M*K*‖v‖*‖A-B‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hd' t ht).hasDerivWithinAt) (fun t ht => hb₀ t (Ico_subset_Icc_self ht))
  simpa only [U,mix,P,one_smul,sub_add_cancel,zero_smul,zero_add] using! hh

#print axioms LineBody.lipschitz
end Flandrin.Graph
