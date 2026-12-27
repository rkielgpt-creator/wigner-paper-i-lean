module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory NormedSpace Complex
open scoped BigOperators Nat
noncomputable section
def expCoeff {d:ℕ} (z:Fin d→ℂ) (k:Fin d→ℕ) : ℂ := ∏ i,(z i)^(k i)/(k i)!
theorem count_multi (d:ℕ) : Measure.pi (fun _:Fin d=>(Measure.count:Measure ℕ)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x; simp
set_option maxHeartbeats 1200000 in
theorem coeff_L1 {d:ℕ} (z:Fin d→ℂ) : Integrable (expCoeff z) Measure.count := by
  have hi (i:Fin d) : Integrable (fun n:ℕ=>(z i)^n/(Nat.factorial n : ℂ)) (Measure.count:Measure ℕ) :=
    integrable_count_iff.mpr (norm_expSeries_div_summable (z i))
  have H := Integrable.fintype_prod (μ:=fun _:Fin d=>(Measure.count:Measure ℕ))
    (f:=fun (i:Fin d) (n:ℕ)=>(z i)^n/(Nat.factorial n:ℂ)) hi
  rw [count_multi] at H
  exact H
theorem coeff_hasSum {d:ℕ} (z:Fin d→ℂ) : HasSum (expCoeff z) (∏ i,Complex.exp (z i)) := by
  have H := (integrable_count_iff.mp (coeff_L1 z)).of_norm.hasSum
  convert! H using 1
  have hd := integral_countable (μ:=Measure.count) (coeff_L1 z)
  simp only [count_real_singleton,one_smul] at hd
  rw [←hd,←count_multi d]
  unfold expCoeff
  rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(Measure.count:Measure ℕ))
    (fun (i:Fin d) (n:ℕ)=>(z i)^n/(Nat.factorial n:ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  have hi0 : Integrable (fun n:ℕ=>(z i)^n/(Nat.factorial n:ℂ)) (Measure.count:Measure ℕ) := integrable_count_iff.mpr (norm_expSeries_div_summable (z i))
  have hi := integral_countable (μ:=Measure.count) hi0
  simp only [count_real_singleton,one_smul] at hi
  rw [hi,Complex.exp_eq_exp_ℂ]
  exact (expSeries_div_hasSum_exp (z i)).tsum_eq.symm
#print axioms coeff_L1
#print axioms coeff_hasSum
end
end Flandrin
