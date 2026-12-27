module
public import CommutingBulkMass
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace Flandrin
open Real Set
noncomputable section
theorem normalized_cut_jet_bound :
 ∃K:ℝ,0<K∧∀E:ℝ,1≤E→∀j:ℕ,j≤2→∀t:ℝ,|iteratedDeriv j (fun s:ℝ=>bulkCut (s/E)) t|≤K:=by
 obtain ⟨C,hC,H⟩:=bulkCut.hasCompactSupport.exists_bound_iteratedFDeriv bulkCut.contDiff 2
 refine ⟨C+1,by linarith,?_⟩
 intro E hE j hj t
 have hh:=H j hj (E⁻¹*t)
 rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hh
 have f:(fun s:ℝ=>bulkCut (s/E))=(fun s:ℝ=>bulkCut (E⁻¹*s)):=by funext u;congr 1;ring
 rw [f,iteratedDeriv_comp_const_mul (bulkCut.contDiff.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ)≤⊤))) E⁻¹]
 rw [abs_mul,abs_pow,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
 have hp:E⁻¹^j≤1:=pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hE)
 exact (mul_le_mul hp hh (abs_nonneg _) zero_le_one).trans (by linarith)
#print axioms normalized_cut_jet_bound
end
end Flandrin