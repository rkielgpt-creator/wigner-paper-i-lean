module
public import OvalContactRescale
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-! Transport of actual analytic frontier charts under scalar dilation. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology
open scoped Pointwise

theorem rescaled_convex_frontier {K : Set ℂ} (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {a : ℝ} (ha : 0 < a) {P : ℂ} (hP : P ∈ frontier K) :
    Convex ℝ (a • K) ∧ (interior (a • K)).Nonempty ∧ a • P ∈ frontier (a • K) := by
  let E : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero a ha.ne'
  refine ⟨hConv.smul a, ?_, ?_⟩
  · rw [interior_smul₀ ha.ne']
    obtain ⟨x,hx⟩ := hInt
    exact ⟨a • x,x,hx,rfl⟩
  · change E P ∈ frontier (E '' K)
    rw [← E.image_frontier]
    exact ⟨P,hP,rfl⟩

/-- Undo scalar dilation on a local analytic chart and its analytic angle. -/
theorem analytic_frontier_chart_unscale {K : Set ℂ} {a : ℝ} (ha : 0 < a)
    {P : ℂ} {q : ℝ → ℂ} {t : ℝ} (hpoint : q t = a • P)
    (hreg : ∀ᶠ u in 𝓝 t, AnalyticAt ℝ q u ∧ deriv q u ≠ 0 ∧ q u ∈ frontier (a • K))
    (hchart : map q (𝓝 t) = 𝓝[frontier (a • K)] (a • P))
    {θ : ℂ → ℝ} (hθ : AnalyticAt ℝ θ (a • P)) (ht : θ (a • P) = t)
    (hl : ∀ᶠ u in 𝓝 t, θ (q u) = u)
    (hr : ∀ᶠ z in 𝓝[frontier (a • K)] (a • P), q (θ z) = z) :
    let f := fun u => a⁻¹ • q u
    let ψ := fun z : ℂ => θ (a • z)
    f t = P ∧ (∀ᶠ u in 𝓝 t, AnalyticAt ℝ f u ∧ deriv f u ≠ 0 ∧ f u ∈ frontier K) ∧
      map f (𝓝 t) = 𝓝[frontier K] P ∧ AnalyticAt ℝ ψ P ∧ ψ P = t ∧
      (∀ᶠ u in 𝓝 t, ψ (f u) = u) ∧
      (∀ᶠ z in 𝓝[frontier K] P, f (ψ z) = z) := by
  let E : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero a ha.ne'
  let f := fun u => a⁻¹ • q u
  have hf : f = E.symm ∘ q := by
    funext u
    rw [Function.comp_apply, Homeomorph.smulOfNeZero_symm_apply]
  have hpoint' : f t = P := by
    change a⁻¹ • q t = P
    rw [hpoint,inv_smul_smul₀ ha.ne']
  have hfwd : E '' frontier K = frontier (a • K) := E.image_frontier K
  have hback : E.symm '' frontier (a • K) = frontier K := by
    rw [← hfwd,Set.image_image]
    simp
  have hinj : Function.Injective (fun z : ℂ => a⁻¹ • z) := smul_right_injective ℂ (inv_ne_zero ha.ne')
  have hm : map E (𝓝[frontier K] P) = 𝓝[frontier (a • K)] (a • P) := by
    rw [E.isEmbedding.map_nhdsWithin_eq,hfwd]
    rfl
  refine ⟨hpoint',?_,?_,?_,ht,?_,?_⟩
  · filter_upwards [hreg] with u ⟨hqa,hqd,hqf⟩
    have hd := hqa.differentiableAt.hasDerivAt.const_smul a⁻¹
    refine ⟨hqa.const_smul (c := a⁻¹),?_,?_⟩
    · change deriv f u ≠ 0
      rw [show deriv f u = a⁻¹ • deriv q u from hd.deriv]
      exact fun hn => hqd (hinj (hn.trans (smul_zero _).symm))
    · change (E.symm ∘ q) u ∈ frontier K
      rw [← hback]
      exact ⟨q u,hqf,rfl⟩
  · change map f (𝓝 t) = _
    rw [hf,← map_map,hchart,E.symm.isEmbedding.map_nhdsWithin_eq,hback]
    exact congrArg (𝓝[frontier K] ·) (E.symm_apply_apply P)
  · have hA : AnalyticAt ℝ (fun z : ℂ => a • z) P := analyticAt_id.const_smul (c := a)
    exact hθ.comp hA
  · filter_upwards [hl] with u hu
    rwa [smul_inv_smul₀ ha.ne']
  · have hT : Tendsto E (𝓝[frontier K] P) (𝓝[frontier (a • K)] (a • P)) := hm.le
    filter_upwards [hT.eventually hr] with z hz
    change q (θ (a • z)) = a • z at hz
    rw [hz,inv_smul_smul₀ ha.ne']

#print axioms rescaled_convex_frontier
#print axioms analytic_frontier_chart_unscale
end Wigner.Oval
