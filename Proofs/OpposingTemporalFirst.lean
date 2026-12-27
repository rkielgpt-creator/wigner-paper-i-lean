module
public import OpposingTemporalPerturbation

@[expose] public section

/-!
The first bound under the local C² smallness criterion alone. No
assumption on a critical branch, on the behavior of the phase derivatives
outside the original box, or on the mixed φ_UW derivative is used.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

structure LocalPhase (a b c d z₀ z₁ μ M ε ρ : ℝ) (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  smoothA : ContDiff ℝ ∞ α
  smoothC : ContDiff ℝ ∞ γ
  smoothF : smooth φ
  pos : 0 < μ
  curvature_nn : 0 ≤ M
  phase_nn : 0 ≤ ε
  small : M*ε < μ^2
  slope : ∀ z ∈ Icc z₀ z₁, μ ≤ deriv α z
  zz : ∀ w ∈ Icc a b, ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d, |curvature α γ ρ z t w| ≤ M
  tt : ∀ w ∈ Icc a b, ∀ t ∈ Icc c d, |du (du φ) t w| ≤ ε

variable {a b c d z₀ z₁ μ M ε R N C B L p ρ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

namespace LocalPhase

theorem regular (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ) :
    RegularFamily (view (temporalPhase α γ φ ρ)) := by
  have hz : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2.2) := contDiff_snd.comp contDiff_snd
  exact ((hz.sub ((h.smoothA.comp hz).mul ht)).sub
    (((h.smoothC.comp hz).mul contDiff_const).mul contDiff_fst)).add
    (h.smoothF.comp (ht.prodMk contDiff_fst))

theorem grad_z (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ) (x w z t : ℝ) :
    grad (physical α γ φ ρ x w) true (z,t) = 1-deriv α z*t-deriv γ z*ρ^2*w := by
  have hd := (phi_diff h.regular x w (z,t)).hasFDerivAt.comp_hasDerivAt z
    (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))
  have ha := (h.smoothA.differentiable (by simp) z).hasDerivAt
  have hc := (h.smoothC.differentiable (by simp) z).hasDerivAt
  exact hd.unique (((((hasDerivAt_id' z).sub (ha.mul_const t)).sub
    ((hc.mul_const (ρ^2)).mul_const w)).add_const (φ t w)).sub_const (x*t))

theorem grad_t (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ) (x w z t : ℝ) :
    grad (physical α γ φ ρ x w) false (z,t) = -α z+du φ t w-x := by
  have hd := (phi_diff h.regular x w (z,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))
  have hi := hasDerivAt_id' t
  have ht := ((((hi.const_mul (α z)).const_sub z).sub_const (γ z*ρ^2*w)).add
    (h.smoothF.slice t w).1).sub (hi.const_mul x)
  simp only [mul_one] at ht
  exact hd.unique ht

theorem hessian (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ) (x : ℝ) {w : ℝ}
    (hw : w ∈ Icc a b) : Hessian c d z₀ z₁ μ M ε (physical α γ φ ρ x w) := by
  intro z hz t ht
  simp only [h.grad_z,h.grad_t]
  have ha := (h.smoothA.differentiable (by simp) z).hasDerivAt
  have hd := ((smooth_deriv h.smoothA).differentiable (by simp) z).hasDerivAt
  have hg := ((smooth_deriv h.smoothC).differentiable (by simp) z).hasDerivAt
  have h₁ := ((hd.mul_const t).const_sub 1).fun_sub ((hg.mul_const (ρ^2)).mul_const w)
  have h₂ := (ha.neg.add_const (du φ t w)).sub_const x
  have h₃ := (((hasDerivAt_id' t).const_mul (deriv α z)).const_sub 1).sub_const
    (deriv γ z*ρ^2*w)
  have h₄ := (((h.smoothF.left.slice t w).1).const_add (-α z)).sub_const x
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,h₃.differentiableAt,h₄.differentiableAt,?_⟩
  change HasDerivAt (fun u => -α u + du φ t w - x) _ z at h₂
  rw [h₁.deriv,h₂.deriv,h₃.deriv,h₄.deriv,mul_one,abs_neg]
  rw [show -(deriv (deriv α) z*t)-deriv (deriv γ) z*ρ^2*w =
    -curvature α γ ρ z t w by unfold curvature; ring,abs_neg]
  have hm := (h.slope z hz).trans (le_abs_self _)
  exact ⟨h.zz w hw z hz t ht,hm,by simpa using hm,h.tt w hw t ht⟩

end LocalPhase

theorem first_uniform (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ)
    (hR : 1 ≤ R) (hN : 0 ≤ N) (hB : 1 ≤ B)
    (ht : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R N (temporalPhase α γ φ ρ z w))
    (hg : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular (box c d z₀ z₁) B 4 (physical α γ φ ρ x w))
    (hp : Packet a b c d z₀ z₁ C L p ρ H) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      roughCost a b c d z₀ z₁ R N C μ M ε B * (√L*ρ)*‖f‖ := by
  have hc : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.1,q.1,q.2.2)) := by fun_prop
  have ht' := hp.physical hR hN (h.regular.continuous.comp hc) ht
  exact temporal_crude ht' h.pos h.curvature_nn h.phase_nn h.small hB
    (fun x hx w hw => hg x (abs_le.mp (by linarith only [hx])) w (by rwa [uIcc_of_le hp.input]))
    (fun x _ _ hw => h.hessian x hw) hp.jet4 f

theorem first_fixed (h : LocalPhase a b c d z₀ z₁ μ M ε ρ α γ φ) (C : ℝ) :
    ∃ K, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ), Packet a b c d z₀ z₁ C L p ρ H →
      ∀ f : energy a b, MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
      ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤ K * (√L*ρ)*‖f‖ := by
  obtain ⟨R,N,hR,hN,ht⟩ := general_tail h.regular a b c d z₀ z₁
  obtain ⟨B,hB,hg⟩ := regular_general h.regular (box.compact c d z₀ z₁) R a b 4
  exact ⟨_,fun _ _ _ => first_uniform h hR hN hB ht hg⟩

#print axioms first_fixed
end Flandrin.OpposingTemporal.Stationary
