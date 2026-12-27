module
public import OpposingShellSynthesis

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ContinuousLinearMap
variable [CompleteSpace E]
variable {A B : ι → E →L[ℂ] E} {C D M : ℝ}

/-- The left multiplier can depend on q. Only its commutation with
the existing q Fourier cutoff is needed. -/
theorem left_multiplier {Q T : ι → E →L[ℂ] E} (hQ : Bessel (fun i => adjoint (Q i)) C)
    (ht : ∀ i, ‖T i‖ ≤ 1) (hc : ∀ i, (T i).comp (Q i) = (Q i).comp (T i)) :
    Bessel (fun i => adjoint ((T i).comp (Q i))) C := by
  have h := hQ.after (T:=fun i => adjoint (T i)) zero_le_one (fun i => by
    rw [LinearIsometryEquiv.norm_map];exact ht i)
  rw [one_mul] at h
  have he : (fun i => adjoint ((T i).comp (Q i))) =
      fun i => (adjoint (T i)).comp (adjoint (Q i)) := by
    funext i
    rw [hc,adjoint_comp]
  rw [he]
  exact h

def ordered (Q : ι → E →L[ℂ] E) (D : κ → E →L[ℂ] E)
    (P : ι → κ → E →L[ℂ] E) (F : κ → E →L[ℂ] E)
    (p : ι × κ) (H : E →L[ℂ] E) :=
  ((Q p.1).comp (D p.2)).comp (H.comp ((P p.1 p.2).comp (F p.2)))

/-- Ordered double-shell summation. The index map is injective at
fixed κ since the dyadic sizes q and ρ determine η. The estimate
holds for arbitrary finite subfamilies, with no rectangle assumption. -/
theorem double_sum {Q : ι → E →L[ℂ] E} {D : κ → E →L[ℂ] E}
    {P : ι → κ → E →L[ℂ] E} {F : κ → E →L[ℂ] E}
    {cq cd cp cf : ℝ} (hq : Bessel (fun q => adjoint (Q q)) cq)
    (hd : Bessel (fun r => adjoint (D r)) cd) (hp : ∀ r, Bessel (fun q => P q r) cp)
    (hp₀ : 0 ≤ cp) (hf : Bessel F cf) {p : τ → ι × κ} (hi : Function.Injective p)
    (s : Finset τ) {H : τ → E →L[ℂ] E} (hM : 0 ≤ M) (hh : ∀ i ∈ s, ‖H i‖ ≤ M) :
    ‖∑ i ∈ s, ordered Q D P F (p i) (H i)‖ ≤ (cd*cq)*M*(cp*cf) := by
  have ha := (hf.stack (P:=fun r q => P q r) hp hp₀).reindex
    (Prod.swap_injective.comp hi)
  have hb : Bessel (fun i => adjoint ((Q (p i).1).comp (D (p i).2))) (cd*cq) := by
    simp only [adjoint_comp]
    exact (hq.stack (P:=fun _ r => adjoint (D r)) (fun _ => hd) hd.nonneg).reindex hi
  exact blocks ha hb s hM hh

end Flandrin.OpposingShell
