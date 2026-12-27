module
public import PacketSeries
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators ENNReal
noncomputable section
def gammaCoeff {d:ℕ} (z:Fin d→ℂ) (k:Fin d→ℕ) : ℂ :=
  ∏ i,(Real.sqrt ((2:ℝ)^(k i)/(Nat.factorial (k i):ℝ)):ℂ)*(z i)^(k i)
theorem gamma_cross {d:ℕ} (z w:Fin d→ℂ) (k:Fin d→ℕ) :
    gammaCoeff z k * conj (gammaCoeff w k) = expCoeff (fun i=>2*z i*conj (w i)) k := by
  unfold gammaCoeff expCoeff
  rw [map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let v:ℝ := 2^(k i)/(Nat.factorial (k i):ℝ)
  have hv : 0≤v := by unfold v; positivity
  have hs : ((Real.sqrt v:ℝ):ℂ)^2=(v:ℂ) := by exact_mod_cast Real.sq_sqrt hv
  simp only [map_mul,map_pow,Complex.conj_ofReal,mul_pow]
  change ((Real.sqrt v:ℂ)*(z i)^_) * ((Real.sqrt v:ℂ)*(conj (w i))^_) = _
  calc
    _ = (Real.sqrt v:ℂ)^2 * (z i)^(k i)*(conj (w i))^(k i) := by ring
    _ = _ := by rw [hs]; unfold v; push_cast; ring
theorem gamma_mem {d:ℕ} (z:Fin d→ℂ) :
    Memℓp (gammaCoeff z) 2 := by
  have H := integrable_count_iff.mp (coeff_L1 (fun i=>2*z i*conj (z i)))
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
  convert! H using 1
  ext k
  rw [←gamma_cross z z k,norm_mul,norm_conj]
  simp [Real.rpow_two,sq]
abbrev FockH (d:ℕ) := lp (fun _:Fin d→ℕ=>ℂ) 2
def feature {d:ℕ} (z:Fin d→ℂ) : FockH d := ⟨gammaCoeff z,gamma_mem z⟩
theorem feature_gram {d:ℕ} (z w:Fin d→ℂ) :
    ⟪feature w,feature z⟫ = ∏ i,Complex.exp (2*z i*conj (w i)) := by
  rw [lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr fun k=>?_) (coeff_hasSum (fun i=>2*z i*conj (w i))).tsum_eq
  exact gamma_cross z w k
#print axioms gamma_cross
#print axioms feature_gram
end
end Flandrin
