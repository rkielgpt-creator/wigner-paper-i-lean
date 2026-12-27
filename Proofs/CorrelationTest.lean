module
public import RidgeSlice
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-! Continuity and integrability of position-tested L² correlations. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

def shifted (f : WaveSpace) (t : ℝ) : WaveSpace :=
  Lp.compMeasurePreserving (fun q => q+t) (measurePreserving_add_right volume t) f

theorem shifted_continuous (f : WaveSpace) : Continuous (shifted f) := by
  let T : C(ℝ × ℝ, ℝ) := ⟨fun x => x.2+x.1, by fun_prop⟩
  have hm (t : ℝ) : MeasurePreserving (T.curry t) volume volume :=
    measurePreserving_add_right volume t
  exact (continuous_const (y := f)).compMeasurePreservingLp T.curry.continuous hm (by norm_num)

theorem shifted_ae (f : WaveSpace) (t : ℝ) :
    ∀ᵐ q : ℝ, shifted f t q = f (q+t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t)

def testSlice (f g : WaveSpace) (S : Set ℝ) (y : ℝ) : ℂ :=
  ∫ q in S, correlation f g q y

theorem testSlice_continuous (f g : WaveSpace) (S : Set ℝ) :
    Continuous (testSlice f g S) := by
  let A := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 S
  have he : testSlice f g S = fun y => inner ℂ (A (shifted g (-y))) (A (shifted f y)) := by
    funext y
    rw [testSlice, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ S (shifted g (-y)),
      LpToLpRestrictCLM_coeFn ℂ S (shifted f y), ae_restrict_of_ae (shifted_ae f y),
      ae_restrict_of_ae (shifted_ae g (-y))] with q h₁ h₂ h₃ h₄
    rw [RCLike.inner_apply, show A (shifted f y) q = _ from h₂, show A (shifted g (-y)) q = _ from h₁,
      h₃,h₄, correlation, sub_eq_add_neg]
  rw [he]
  exact (A.continuous.comp ((shifted_continuous g).comp continuous_neg)).inner
    (A.continuous.comp (shifted_continuous f))

theorem correlation_measurable (f g : WaveSpace) :
    StronglyMeasurable (Function.uncurry (correlation f g)) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  exact ((hf.comp (measurable_fst.add measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (hg.comp (measurable_fst.sub measurable_snd)))).stronglyMeasurable

theorem correlation_integrable (f g : WaveSpace) (q : ℝ) :
    Integrable (correlation f g q) := by
  have h₁ := (Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume q)
  have h₂ := (Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_sub_left volume q)
  have hi := h₁.integrable_mul h₂.star
  unfold correlation
  simpa only [Pi.mul_def, Pi.star_def, Complex.star_def, Function.comp] using hi

private theorem corr_estimate (u v : ℝ → ℂ) (q : ℝ)
    (hu : Integrable (fun x => ‖u x‖^2)) (hv : Integrable (fun x => ‖v x‖^2))
    (hc : Integrable (correlation u v q)) :
    (∫ y : ℝ, ‖correlation u v q y‖) ≤
    (∫ x : ℝ, ‖u x‖^2) + (∫ x : ℝ, ‖v x‖^2) := by
  have h₁ := hu.comp_add_left q
  have h₂ := (Measure.measurePreserving_sub_left volume q).integrable_comp_of_integrable hv
  have ht := integral_mono hc.norm (h₁.add h₂)
  have hp (y : ℝ) : ‖correlation u v q y‖ ≤ ‖u (q+y)‖^2 + ‖v (q-y)‖^2 := by
    rw [correlation, norm_mul, RCLike.norm_conj]
    nlinarith only [sq_nonneg (‖u (q+y)‖-‖v (q-y)‖), sq_nonneg ‖u (q+y)‖, sq_nonneg ‖v (q-y)‖]
  specialize ht hp
  rw [integral_add' h₁ h₂] at ht
  simp only [Function.comp] at ht
  rw [integral_add_left_eq_self (fun x => ‖u x‖^2) q,
    integral_sub_left_eq_self (fun x => ‖v x‖^2) volume q] at ht
  exact ht

theorem correlation_bound (f g : WaveSpace) (q : ℝ) :
    (∫ y : ℝ, ‖correlation f g q y‖) ≤
    (∫ x : ℝ, ‖f x‖^2) + (∫ x : ℝ, ‖g x‖^2) := by
  have hi (u : WaveSpace) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  exact corr_estimate f g q (hi f) (hi g) (correlation_integrable f g q)

theorem correlation_test_integrable (f g : WaveSpace) {S : Set ℝ} (hS : volume S < ⊤) :
    Integrable (Function.uncurry (correlation f g)) ((volume.restrict S).prod volume) := by
  have hm := correlation_measurable f g
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (correlation_integrable f g), ?_⟩
  have hi : IntegrableOn (fun _ : ℝ => (∫ x : ℝ, ‖f x‖^2) + (∫ x : ℝ, ‖g x‖^2)) S :=
    integrableOn_const hS.ne
  have hc : StronglyMeasurable (fun q : ℝ => ∫ y : ℝ, ‖correlation f g q y‖) :=
    StronglyMeasurable.integral_prod_right (f := fun q y => ‖correlation f g q y‖) hm.norm
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact correlation_bound f g q

#print axioms testSlice_continuous
#print axioms correlation_test_integrable
end Wigner.Fock
