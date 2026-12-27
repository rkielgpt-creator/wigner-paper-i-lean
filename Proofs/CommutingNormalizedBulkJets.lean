module
public import CommutingPhysicalBulkJets
public import CommutingCutoffJets
public import CommutingWeightedBulk
public import CommutingProductJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace Flandrin
open Real Filter Set
open scoped Topology
noncomputable section
theorem weighted_mode_jet_in_band (n:ℕ){t:ℝ}(hE:40≤2*(n:ℝ)+1)(ht:t/(2*n+1)∈Icc (1/20:ℝ) (19/20))(j:ℕ)(hj:j≤2):
 |iteratedDeriv j (fun s:ℝ=>sqrt (2*(n:ℝ)+1)*wLag n s) t|≤630:=by
 let E:=2*(n:ℝ)+1
 have hp:0<E:=by dsimp [E];positivity
 change t/E∈Icc (1/20:ℝ) (19/20) at ht
 obtain ⟨A,B,C⟩:=physical_wLag_bulk_jets n t hE (by have h:=(le_div_iff₀ hp).mp ht.1;change E/20≤t;linarith) (by have h:=(div_le_iff₀ hp).mp ht.2;change t≤19*E/20;linarith)
 have h1:deriv (wLag n)=dwLag n:=funext fun t=>(wLag_deriv n t).deriv
 have h2:deriv (dwLag n)=ddwLag n:=funext fun t=>(dwLag_deriv n t).deriv
 rw [iteratedDeriv_const_mul_field]
 interval_cases j
 · simpa using A.trans (show (30:ℝ)≤630 by norm_num)
 · simpa only [iteratedDeriv_one,h1] using B.trans (show (30:ℝ)≤630 by norm_num)
 · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,h1,h2] using C
#print axioms weighted_mode_jet_in_band
end
end Flandrin