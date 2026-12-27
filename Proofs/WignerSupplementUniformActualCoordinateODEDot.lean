module
public import WignerSupplementActualNormalizedPureLeftBodiesDot
public import WignerSupplementActualSecondKindMatrixChartDot
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! Actual quantitative coordinate ODE receiver. The uniform
interval follows from the true ball-preserving Picard-Lindelöf
fixed point and common finite Lipschitz/size bounds in the
normalized coordinate space. Identification with a matrix curve
uses uniqueness of its ordinary linear right-body ODE; no
uniform bound on ambient frame condition numbers is needed.
The normalized chart differential and vector-field bounds
are explicit hypotheses to be discharged. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric ODE
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Ball-preserving variant of the pinned Mathlib Picard-Lindelöf
differential theorem, retaining the fixed point's actual closed
ball membership. Proof follows the existing public
IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
construction (Mathlib, Apache-2.0); this extra conclusion is
essential for a local chart whose inverse is only defined on
that ball. -/
theorem paperPicard_solution_inClosedBall_dot
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀=x ∧
      ∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a ∧
        HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α,hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj,by rw [FunSpace.compProj_val,←hα,FunSpace.next_apply₀],?_⟩
  intro t ht
  refine ⟨α.compProj_mem_closedBall hf.mul_max_le,?_⟩
  apply hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [←hα]
  rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]

/-- One common positive coordinate-ODE interval for every
member of an arbitrary parameter family. No compactness premise
on the parameter set itself is needed once uniform quantitative
bounds are given. -/
theorem paperUniformPicard_zeroSolution_dot {Θ : Type*} (f : Θ → ℝ → E → E)
    (T : ℝ) (hT : 0 < T) (a L K : ℝ≥0) (ha : 0 < a)
    (hLip : ∀ θ, ∀ t ∈ Icc (-T) T, LipschitzOnWith K (f θ t) (closedBall 0 a))
    (hCont : ∀ θ, ∀ x ∈ closedBall (0:E) a, ContinuousOn (fun t => f θ t x) (Icc (-T) T))
    (hNorm : ∀ θ, ∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:E) a, ‖f θ t x‖ ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧ ∀ θ, ∃ c : ℝ → E, c 0=0 ∧
      ∀ t ∈ Ioo (-ε) ε, c t ∈ closedBall 0 a ∧ HasDerivAt c (f θ t (c t)) t := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  let ε := min T ((a:ℝ)/(1+(L:ℝ)))
  have hε : 0 < ε := lt_min hT (div_pos ha' (by positivity))
  have hεT : ε ≤ T := min_le_left _ _
  have hεL : ε ≤ (a:ℝ)/(1+(L:ℝ)) := min_le_right _ _
  have hsub : Icc (-ε) ε ⊆ Icc (-T) T :=
    Icc_subset_Icc (neg_le_neg hεT) hεT
  let t₀ : Icc (-ε) ε := ⟨0,⟨by linarith,by linarith⟩⟩
  have htime : (L:ℝ)*max (ε-(t₀:ℝ)) ((t₀:ℝ)-(-ε)) ≤ (a:ℝ)-0 := by
    change (L:ℝ)*max (ε-0) (0-(-ε)) ≤ (a:ℝ)-0
    simp only [sub_zero,sub_neg_eq_add,zero_add,max_self]
    calc
      _ ≤ (L:ℝ)*((a:ℝ)/(1+(L:ℝ))) := mul_le_mul_of_nonneg_left hεL (NNReal.coe_nonneg _)
      _ ≤ (a:ℝ) := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < 1+(L:ℝ))).mpr
        nlinarith
  refine ⟨ε,hε,hεT,?_⟩
  intro θ
  have hpl : IsPicardLindelof (f θ) t₀ (0:E) a 0 L K :=
    ⟨fun t ht => hLip θ t (hsub ht),fun x hx => (hCont θ x hx).mono hsub,
      fun t ht x hx => hNorm θ t (hsub ht) x hx,htime⟩
  obtain ⟨c,hc,hbody⟩ := paperPicard_solution_inClosedBall_dot hpl
    (mem_closedBall_self (show (0:ℝ)≤0 from le_rfl))
  refine ⟨c,hc,?_⟩
  intro t ht
  obtain ⟨hm,hd⟩ := hbody t (Ioo_subset_Icc_self ht)
  exact ⟨hm,hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

#print axioms paperPicard_solution_inClosedBall_dot
#print axioms paperUniformPicard_zeroSolution_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric
open scoped Matrix.Norms.Operator Topology NNReal

/-- The actual matrix right-body ODE Z′=Z D has unique solutions
on a real interval if the common D is continuous on the closed
interval. The resulting ambient Lipschitz constant may depend
on the frame parameter: only exact uniqueness, not a uniform
ambient norm, is used. -/
theorem paperActualMatrixBodyODE_unique_dot {d : ℕ} (Z U D : ℝ → Mat d)
    (T : ℝ) (hT : 0 < T) (hD : ContinuousOn D (Icc (-T) T))
    (hZ : ∀ t ∈ Ioo (-T) T, HasDerivAt Z (Z t*D t) t)
    (hU : ∀ t ∈ Ioo (-T) T, HasDerivAt U (U t*D t) t)
    (h₀ : Z 0=U 0) : EqOn Z U (Ioo (-T) T) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  let K : ℝ≥0 := ⟨max 0 B,le_max_left _ _⟩
  let V := fun t (x : Mat d) => x*D t
  have hLip (t : ℝ) (ht : t ∈ Ioo (-T) T) : LipschitzWith K (V t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖x*D t-y*D t‖ ≤ (K:ℝ)*‖x-y‖
    rw [←sub_mul]
    calc
      _ ≤ ‖x-y‖*‖D t‖ := norm_mul_le _ _
      _ ≤ ‖x-y‖*(K:ℝ) :=
        mul_le_mul_of_nonneg_left ((hB t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _ => Set.univ)
    (v:=V) (t₀:=0) (fun t ht => (hLip t ht).lipschitzOnWith)
    ⟨by linarith,by linarith⟩
    (fun t ht => ⟨hZ t ht,mem_univ _⟩) (fun t ht => ⟨hU t ht,mem_univ _⟩) h₀

/-- A true uniform normalized coordinate ODE realization.
The coordinate differential law is about the actual matrix
chart, not a formal Lie algebra: A(t,c) applied to the actual
coordinate vector field gives Φ(c)D(t). Picard provides a
solution in the common chart ball, then actual matrix-body
ODE uniqueness identifies Φ(c(t)) with the original Z(t)
on one common open interval. -/
theorem paperUniformActualMatrixCoordinateODE_realization_dot
    {d : ℕ} {Θ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : Θ → E → Mat d) (Z D : Θ → ℝ → Mat d) (f : Θ → ℝ → E → E)
    (T : ℝ) (hT : 0 < T) (a L K : ℝ≥0) (ha : 0 < a)
    (hLip : ∀ θ, ∀ t ∈ Icc (-T) T, LipschitzOnWith K (f θ t) (closedBall 0 a))
    (hCont : ∀ θ, ∀ x ∈ closedBall (0:E) a, ContinuousOn (fun t => f θ t x) (Icc (-T) T))
    (hNorm : ∀ θ, ∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:E) a, ‖f θ t x‖ ≤ L)
    (hZ₀ : ∀ θ, Z θ 0 = Φ θ 0)
    (hD : ∀ θ, ContinuousOn (D θ) (Icc (-T) T))
    (hZ : ∀ θ, ∀ t ∈ Ioo (-T) T, HasDerivAt (Z θ) (Z θ t*D θ t) t)
    (hΦ : ∀ θ, ∀ t ∈ Ioo (-T) T, ∀ c ∈ closedBall (0:E) a,
      ∃ A : E →L[ℝ] Mat d, HasFDerivAt (Φ θ) A c ∧ A (f θ t c) = Φ θ c*D θ t) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧ ∀ θ, ∃ c : ℝ → E, c 0=0 ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ closedBall 0 a ∧ HasDerivAt c (f θ t (c t)) t) ∧
      ∀ t ∈ Ioo (-ε) ε, Z θ t = Φ θ (c t) := by
  obtain ⟨ε,hε,hεT,hC⟩ := Wigner.SupplementPV.AnalyticWordControlDot.paperUniformPicard_zeroSolution_dot
    f T hT a L K ha hLip hCont hNorm
  have hsub : Icc (-ε) ε ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg hεT) hεT
  have hsub' : Ioo (-ε) ε ⊆ Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hεT) hεT
  refine ⟨ε,hε,hεT,?_⟩
  intro θ
  obtain ⟨c,hc,hcd⟩ := hC θ
  let U := fun t => Φ θ (c t)
  have hU (t : ℝ) (ht : t∈Ioo (-ε) ε) : HasDerivAt U (U t*D θ t) t := by
    obtain ⟨A,hA,hAd⟩ := hΦ θ t (hsub' ht) (c t) (hcd t ht).1
    unfold U
    rw [← hAd]
    exact hA.comp_hasDerivAt t (hcd t ht).2
  have h₀ : Z θ 0=U 0 := by simp only [hZ₀,U,hc]
  have he := paperActualMatrixBodyODE_unique_dot (Z θ) U (D θ) ε hε ((hD θ).mono hsub)
    (fun t ht => hZ θ t (hsub' ht)) hU h₀
  exact ⟨c,hc,hcd,he⟩

#print axioms paperActualMatrixBodyODE_unique_dot
#print axioms paperUniformActualMatrixCoordinateODE_realization_dot
end Flandrin.Graph
