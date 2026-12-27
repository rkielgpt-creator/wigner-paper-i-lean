module
public import OpposingSmallPacket
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-! Uniform L² derivative costs for compact families of amplitudes.
The parameter need only range over a compact subset. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric LineDeriv
open scoped SchwartzMap ContDiff

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
  {F : P × V → ℂ} {H : P → 𝓢(V,ℂ)}

theorem spatial_deriv (hF : ContDiff ℝ ∞ F) (he : ∀ p x, H p x = F (p,x))
    (p : P) (x v : V) : (∂_{v} (H p)) x = fderiv ℝ F (p,x) (0,v) := by
  have hc : (H p : V → ℂ) = F ∘ (fun y => (p,y)) := funext (he p)
  have hd := ((contDiff_infty_iff_fderiv.mp hF).1 (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right p x)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,hc]
  exact congrArg (fun L : V →L[ℝ] ℂ => L v) hd.fderiv

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K : Set P} {s : ℝ}

omit [NormedSpace ℝ P] in
theorem compact_norm (hK : IsCompact K) (hF : Continuous F)
    (he : ∀ p x, H p x = F (p,x))
    (hs : ∀ p, tsupport (H p : V → ℂ) ⊆ closedBall 0 s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ltwo (H p) ≤ C := by
  let B := closedBall (0:V) s
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0:V) s)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨√(C^2*volume.real B),Real.sqrt_nonneg _,fun p hp => ?_⟩
  rw [ltwo]
  apply Real.sqrt_le_sqrt
  have hz (x : V) (hx : x ∉ B) : ‖H p x‖^2 = 0 := by
    have hx' : H p x = 0 := by
      by_contra h
      exact hx (hs p (subset_tsupport (H p : V → ℂ) h))
    simp [hx']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top ?_
  intro x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),he]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC (p,x) ⟨hp,hx⟩) _

theorem compact_jet (hK : IsCompact K) (hF : ContDiff ℝ ∞ F)
    (he : ∀ p x, H p x = F (p,x))
    (hs : ∀ p, tsupport (H p : V → ℂ) ⊆ closedBall 0 s)
    (b : OrthonormalBasis ι ℝ V) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, jet b n (H p) ≤ C := by
  induction n generalizing H F with
  | zero =>
    simpa only [jet_zero] using compact_norm hK hF.continuous he hs
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih hF he hs
    have hd (i : ι) : ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, jet b n (∂_{b i} (H p)) ≤ D := by
      let F' := fun z : P × V => fderiv ℝ F z (0,b i)
      have hf : ContDiff ℝ ∞ F' :=
        (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const
      exact ih (H := fun p => ∂_{b i} (H p)) hf (fun p x => spatial_deriv hF he p x (b i))
        (fun p => (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans (hs p))
    choose D hD hd using hd
    refine ⟨C + ∑ i, D i,add_nonneg hC (Finset.sum_nonneg fun i _ => hD i),
      fun p hp => ?_⟩
    rw [jet_succ]
    exact add_le_add (h p hp) (Finset.sum_le_sum fun i _ => hd i p hp)

#print axioms compact_norm
#print axioms compact_jet
end Flandrin.OpposingCutoff.Small
