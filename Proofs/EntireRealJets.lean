module
public import ShellCauchy
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace Flandrin
open Real Complex Metric
noncomputable section
theorem entire_real_jets (f:ℂ→ℂ) (hf:Differentiable ℂ f) (j:ℕ)(t:ℝ):
 iteratedDeriv j (fun s:ℝ=>(f (s:ℂ)).re) t=(iteratedDeriv j f (t:ℂ)).re :=by
  induction j generalizing t with
  | zero=>simp
  | succ j ih=>
    have hfun:iteratedDeriv j (fun s:ℝ=>(f (s:ℂ)).re)=fun t:ℝ=>(iteratedDeriv j f (t:ℂ)).re:=funext ih
    rw [iteratedDeriv_succ,iteratedDeriv_succ,hfun]
    have hD : Differentiable ℂ (iteratedDeriv j f) :=
      (hf.contDiff (n:=⊤)).differentiable_iteratedDeriv j (by simp)
    exact ((hD (t:ℂ)).hasDerivAt.real_of_complex).deriv
def shellBump : ContDiffBump (0:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
theorem shellBump_one {s:ℝ} (hs:|s|≤1/2):shellBump s=1:=
 shellBump.one_of_mem_closedBall (by simpa [shellBump,mem_closedBall,Real.dist_eq] using hs)
theorem shellBump_out {s:ℝ} (hs:1≤|s|):shellBump s=0:=
 shellBump.zero_of_le_dist (by simpa [shellBump,Real.dist_eq] using hs)
theorem shellBump_jets:∃L:ℝ, 0≤L ∧ ∀j≤2,∀s:ℝ, |iteratedDeriv j shellBump s|≤L :=by
  obtain ⟨L,hL,h⟩:=shellBump.hasCompactSupport.exists_bound_iteratedFDeriv (𝕜:=ℝ) shellBump.contDiff 2
  refine ⟨L,hL,fun j hj s=>?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using h j hj s
#print axioms entire_real_jets
#print axioms shellBump_jets
end
end Flandrin