module
public import OvalFrontierArcs

@[expose] public section

/-!
# Transversality of rays from an interior point

Paper I, Theorem 6.2. The supporting-functional argument of
`PlaneArc.RegularAt.support` applies directly to a real parametrization.
The tangent cannot point along a radial line since the supporting
functional strictly separates the centre from the point of contact.
-/

noncomputable section
namespace Wigner.Oval
open Set Filter Topology

/-- A regular real analytic frontier arc has nonzero angular velocity about
every interior point. The argument requires only convexity of the body. -/
theorem radial_transverse {K : Set ℂ} {c : ℂ} {p : ℝ → ℂ} {a : ℝ}
    (hc : Convex ℝ K) (hi : c ∈ interior K) (hp : AnalyticAt ℝ p a)
    (hd : deriv p a ≠ 0) (hf : ∀ᶠ t in 𝓝 a, p t ∈ frontier K) :
    (deriv p a / (p a - c)).im ≠ 0 := by
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior
    hf.self_of_nhds.2
  have he : closure K ⊆ {z | L z ≤ L (p a)} := by
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior ⟨c,hi⟩]
    exact closure_minimal (fun z hz => (hL z hz).le)
      (isClosed_le L.continuous continuous_const)
  have hmax : IsLocalMax (L ∘ p) a := by
    filter_upwards [hf] with t ht
    exact he ht.1
  have hzero : L (deriv p a) = 0 :=
    hmax.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt a hp.differentiableAt.hasDerivAt)
  have hlt : L c < L (p a) := hL c hi
  have hx : p a - c ≠ 0 := sub_ne_zero.mpr (fun h => hlt.ne' (congrArg L h))
  intro hre
  let r := (deriv p a / (p a - c)).re
  have hr : (r : ℂ) = deriv p a / (p a - c) := Complex.ext rfl hre.symm
  have ht : deriv p a = r • (p a - c) := by
    rw [Complex.real_smul, hr, div_mul_cancel₀ _ hx]
  have hne : r ≠ 0 := fun h => hd (by rw [ht, h, zero_smul])
  rw [ht, map_smul, map_sub, smul_eq_mul] at hzero
  exact mul_ne_zero hne (sub_pos.mpr hlt).ne' hzero

#print axioms radial_transverse
end Wigner.Oval
