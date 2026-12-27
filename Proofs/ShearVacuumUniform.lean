module
public import ShearVacuumProfile
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
@[expose] public section
/-! Bounds for every derivative, uniform in the Cauchy and cutoff scales. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV Set Filter
open scoped Real ContDiff Topology

theorem profile_jets (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv n (profile p.1.1 p.1.2) p.2) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using profile_smooth
  | succ n ih =>
    let F := fun p : (ℝ × ℝ) × ℝ => iteratedDeriv n (profile p.1.1 p.1.2) p.2
    have h (p : (ℝ × ℝ) × ℝ) :
        iteratedDeriv (n+1) (profile p.1.1 p.1.2) p.2 = fderiv ℝ F p (0,1) := by
      rw [iteratedDeriv_succ]
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt (f:=fun t => (p.1,t)) p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
    simp_rw [h]
    exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem profile_tail (u v t : ℝ) (ht : t ∉ Icc (-2:ℝ) 2) : profile u v t = 0 :=
  profile_support u v (Or.inr (le_of_not_ge (fun h => ht (abs_le.mp h))))

theorem profile_uniform (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ t : ℝ, ‖iteratedDeriv n (profile u v) t‖ ≤ A := by
  let B := Icc (0:ℝ) 1
  have hc : IsCompact ((B ×ˢ B) ×ˢ Icc (-2:ℝ) 2) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (profile_jets n).continuous.continuousOn
  refine ⟨max A 0,le_max_right _ _,fun u hu v hv t => ?_⟩
  by_cases ht : t ∈ Icc (-2:ℝ) 2
  · exact (hA ((u,v),t) ⟨⟨hu,hv⟩,ht⟩).trans (le_max_left _ _)
  have h₀ : profile u v =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx
    exact profile_tail u v x hx
  have hz : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = 0 := by
    clear hA
    induction n with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ n ih => rw [iteratedDeriv_succ,ih]; simp
  rw [h₀.iteratedDeriv_eq n,hz,Pi.zero_apply,norm_zero]
  exact le_max_right _ _

theorem profile_local :
    ∃ P : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, LocalBump (profile u v) P := by
  obtain ⟨A,_,hA⟩ := profile_uniform 0
  obtain ⟨B,_,hB⟩ := profile_uniform 1
  refine ⟨max A B,fun u hu v hv => ?_⟩
  have hs : ContDiff ℝ ∞ (profile u v) :=
    profile_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => ((u,v),t)) by fun_prop)
  refine ⟨profile_tail u v, fun t => ?_, deriv _, fun t =>
    (hs.differentiable (by simp) t).hasDerivAt, hs.continuous_deriv (by simp),fun t => ?_⟩
  · simpa only [iteratedDeriv_zero] using (hA u hu v hv t).trans (le_max_left A B)
  · simpa only [iteratedDeriv_one] using (hB u hu v hv t).trans (le_max_right A B)

#print axioms profile_uniform
#print axioms profile_local
end Flandrin.InverseCutoff
