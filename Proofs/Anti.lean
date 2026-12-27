module
public import Sym

@[expose] public section
namespace Flandrin
open Matrix Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
def baseKernel {n : ℕ} (a x : Fin n → ℝ) : ℝ := ∏ i, Real.exp (-(a i*x i))
theorem baseKernel_perm {n : ℕ} (a x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    baseKernel a (x ∘ σ.symm) = ∏ i, (eAlt a x) (σ i) i := by
  unfold baseKernel
  rw [← Equiv.prod_comp σ (fun i => Real.exp (-(a i * (x ∘ σ.symm) i)))]
  simp [eAlt]
theorem baseKernel_integrable {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) :
    Integrable (baseKernel a) (orthant n) := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have h (i : Fin n) : Integrable (fun z : ℝ => Real.exp (-(a i*z))) μ := by
    simpa only [μ,IntegrableOn,neg_mul] using integrableOn_exp_mul_Ioi (a := -(a i)) (neg_lt_zero.mpr (ha _)) 0
  exact Integrable.fintype_prod (μ:=fun _ : Fin n => μ) (f:=fun i (z:ℝ) => Real.exp (-(a i*z))) h
/-- Exact signed finite antisymmetrization identity for literal integrals, with
Lebesgue product measure on all positive clocks. -/
theorem orthant_antisym {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (F : (Fin n → ℝ) → ℝ) (Fmeas : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) x, F (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * F x) :
    (∫ x, F x * (eAlt a x).det ∂orthant n) =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ) * (∫ x, F x * baseKernel a x ∂orthant n) := by
  classical
  let M := orthant n
  let g (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) := F x * ((Equiv.Perm.sign σ) • ∏ i, (eAlt a x) (σ i) i)
  have he (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
      g σ x = F (x ∘ σ.symm) * baseKernel a (x ∘ σ.symm) := by
    rw [hF, baseKernel_perm]
    unfold g
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h,Equiv.Perm.sign_symm]
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (g σ) M := by
    have hi := (baseKernel_integrable (a ∘ σ) (fun i => ha _)).bdd_mul
      Fmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB x))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa [g,h,M,baseKernel,eAlt] using hi
    · simpa [g,h,M,baseKernel,eAlt] using hi.neg
  have hp : (fun x => F x * (eAlt a x).det) = fun x => ∑ σ, g σ x := by
    funext x; simp only [det_apply,Finset.mul_sum,g]
  rw [hp,integral_finsetSum _ (fun σ _ => hi σ)]
  have eq (σ : Equiv.Perm (Fin n)) :
      (∫ x, g σ x ∂orthant n) = ∫ x, F x * baseKernel a x ∂orthant n := by
    simp only [funext (he σ)]
    exact orthant_comp_perm σ.symm (fun y => F y * baseKernel a y)
  change (∑ σ, ∫ x, g σ x ∂orthant n) = _
  simp [eq,nsmul_eq_mul]
#print axioms orthant_antisym
end
end Flandrin
