module
public import OvalMorse

@[expose] public section

/-! The stationary parameter of an analytic projection is itself analytic
near any point with nonzero normal acceleration. Both the implicit equation
and uniqueness are local in the pair of variables. -/

noncomputable section
namespace Wigner.Oval
open Real Filter Topology Wigner.Strip.Interior
open scoped ContDiff

variable {t z : ℂ} {X : ℂ → ℂ → ℂ}

theorem exists_analyticRoot (hX : AnalyticAt ℂ (Function.uncurry X) (t,z))
    (hz : X t z = 0) (hn : deriv (X t) z ≠ 0) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c t ∧ c t = z ∧
      (∀ᶠ s in 𝓝 t, X s (c s) = 0) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (t,z), X p.1 p.2 = 0 → c p.1 = p.2) := by
  let F (p : ℂ × ℂ) := (p.1,X p.1 p.2)
  let L := fderiv ℂ (Function.uncurry X) (t,z)
  let A := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod L
  have ha : AnalyticAt ℂ F (t,z) := analyticAt_fst.prod hX
  have hd : HasFDerivAt F A (t,z) := hasFDerivAt_fst.prodMk hX.differentiableAt.hasFDerivAt
  have hl : deriv (X t) z = L (0,1) := (hX.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z))).deriv
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hx : p.1 = 0 := by exact (congrArg Prod.fst hp : (A.toLinearMap p).1 = (0:ℂ))
    have hy : L p = 0 := by exact (congrArg Prod.snd hp : (A.toLinearMap p).2 = (0:ℂ))
    have he : p = p.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp [hx]
    rw [he, map_smul, smul_eq_mul, ← hl] at hy
    exact Prod.ext hx ((mul_eq_zero.mp hy).resolve_right hn)
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t,z) := hd
  have hc : ContDiffAt ℂ ω F (t,z) := ha.contDiffAt
  have hnω : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_zero
  let G := hc.localInverse hd' hnω
  have hs := hc.hasStrictFDerivAt hd' hnω
  have hF : F (t,z) = (t,0) := by simp [F,hz]
  have hg : AnalyticAt ℂ G (t,0) := hF ▸ (hc.to_localInverse hd' hnω).analyticAt
  have hg0 : G (t,0) = (t,z) := by
    simpa only [hF] using hc.localInverse_apply_image hd' hnω
  refine ⟨fun s => (G (s,0)).2, analyticAt_snd.fun_comp hg.curry_left, congrArg Prod.snd hg0, ?_, ?_⟩
  · have hr : ∀ᶠ q in 𝓝 (t,(0:ℂ)), F (G q) = q := by
      simpa only [hF] using! hs.eventually_right_inverse
    have ht : Tendsto (fun s => (s,(0:ℂ))) (𝓝 t) (𝓝 (t,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht.eventually hr] with s h
    change F (G (s,0)) = (s,0) at h
    have hf : (G (s,0)).1 = s := by exact (congrArg Prod.fst h : (F (G (s,0))).1 = s)
    have hh : X (G (s,0)).1 (G (s,0)).2 = 0 := congrArg Prod.snd h
    rwa [hf] at hh
  · filter_upwards [hs.eventually_left_inverse] with p hp
    intro h
    change G (p.1,X p.1 p.2) = p at hp
    rw [h] at hp
    exact congrArg Prod.snd hp

theorem exists_stationaryParam (hX : AnalyticAt ℂ (Function.uncurry X) (t,z))
    (hz : deriv (X t) z = 0) (hn : deriv (deriv (X t)) z ≠ 0) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c t ∧ c t = z ∧
      (∀ᶠ s in 𝓝 t, deriv (X s) (c s) = 0) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (t,z), deriv (X p.1) p.2 = 0 → c p.1 = p.2) :=
  exists_analyticRoot (X := fun s => deriv (X s))
    (analyticOnNhd_deriv_right (T := {(t,z)})
      (fun _ hp => (Set.mem_singleton_iff.mp hp).symm ▸ hX) (t,z) rfl) hz hn

#print axioms exists_stationaryParam
end Wigner.Oval
