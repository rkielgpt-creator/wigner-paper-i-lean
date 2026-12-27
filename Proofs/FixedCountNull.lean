module
public import FixedCountSubset
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Null levels in the joint normal form. For each cut, start every
line at a point outside its level set. A nonzero one-variable analytic
function has isolated zeros. Fubini then gives a nonzero dilation with
null preimage, so the level set itself is null. -/

noncomputable section
namespace Flandrin.FixedCount
open Filter MeasureTheory Matrix Set

theorem ae_ne_of_analytic_rays {m : ℕ} {F : Pair m → ℝ}
    (hF : Measurable F) (y : Pair m) (hy : F y ≠ 0)
    (ha : ∀ x : Pair m, AnalyticOnNhd ℝ (fun t : ℝ => F (t • x + y)) univ) :
    ∀ᵐ x, F x ≠ 0 := by
  have hi (x : Pair m) : ∀ᵐ t : ℝ, F (t • x + y) ≠ 0 := by
    have h := (ha x).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
    rcases h with h | h
    · exact (hy (by simpa using h (mem_univ 0))).elim
    · simpa using h.filter_mono
        (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
  have hm : Measurable (fun z : Pair m × ℝ => F (z.2 • z.1 + y)) :=
    hF.comp (by fun_prop)
  have hs : MeasurableSet {z : Pair m × ℝ | F (z.2 • z.1 + y) ≠ 0} :=
    (measurableSet_eq_fun hm measurable_const).compl
  have h : ∀ᵐ t : ℝ, ∀ᵐ x : Pair m, F (t • x + y) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t => F (t • x + y) ≠ 0) hs).mp (Eventually.of_forall hi)
  obtain ⟨t, ht, he⟩ := (h.and (Measure.ae_ne volume 0)).exists
  let _ : Measure.IsAddHaarMeasure (volume : Measure (Pair m)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Pair m))
    (inv_ne_zero he)).comp (measurePreserving_sub_right volume y).quasiMeasurePreserving
  filter_upwards [hq.ae ht] with x hx
  simpa only [Function.comp_apply, smul_inv_smul₀ he, sub_add_cancel] using hx

namespace FlatData
variable {ι : Type*} {d n : ℕ} (D : FlatData ι n)
    (a : Fin d → ι → ℝ) (θ : ι → ℝ)

private theorem normalPolynomial_ray (i : ι) (x y : Pair (d+n)) :
    AnalyticOnNhd ℝ (fun t : ℝ => θ i + D.normalPolynomial a i
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (d+n))).symm (t • x + y))) univ := by
  let q := fun (t : ℝ) (j : Fin (d+n)) => t * x.1 j + y.1 j
  let p := fun (t : ℝ) (j : Fin (d+n)) => t * x.2 j + y.2 j
  let Q := fun t j => q t (Fin.natAdd d j)
  let P := fun t j => p t (Fin.natAdd d j)
  intro t _
  change AnalyticAt ℝ (fun s => θ i +
    ((∑ j, a j i * ((q s (Fin.castAdd n j))^2 + (p s (Fin.castAdd n j))^2)) +
    (Q s ⬝ᵥ (D.B i *ᵥ Q s) + D.b i ⬝ᵥ Q s + D.c i - D.v i ⬝ᵥ P s))) t
  unfold Q P q p Matrix.mulVec dotProduct
  fun_prop

/-- The level of each genuinely varying constraint is null, simultaneously
for a countable family. No coefficient rank condition is required. -/
theorem normalPolynomial_ne_ae [Countable ι]
    (hn : ∀ i, ∃ x y, D.normalPolynomial a i x ≠ D.normalPolynomial a i y) :
    ∀ᵐ x ∂phaseVolume (d+n), ∀ i, θ i + D.normalPolynomial a i x ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (d+n))
  have mp : MeasurePreserving e (phaseVolume (d+n)) volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (d+n))
  let F := fun x : Pair (d+n) => θ i + D.normalPolynomial a i (e.symm x)
  have hF : Measurable F := measurable_const.add
    ((D.normalPolynomial_measurable a i).comp e.symm.measurable)
  obtain ⟨z, w, hzw⟩ := hn i
  have hex : ∃ y, F y ≠ 0 := by
    by_contra! h
    have hz := h (e z)
    have hw := h (e w)
    simp only [F,e.symm_apply_apply] at hz hw
    exact hzw (add_left_cancel (hz.trans hw.symm))
  obtain ⟨y, hy⟩ := hex
  have h := ae_ne_of_analytic_rays hF y hy (fun x => D.normalPolynomial_ray a θ i x y)
  filter_upwards [mp.quasiMeasurePreserving.ae h] with x hx
  simpa only [F,e.symm_apply_apply] using hx

#print axioms normalPolynomial_ne_ae
end FlatData
#print axioms ae_ne_of_analytic_rays
end Flandrin.FixedCount

