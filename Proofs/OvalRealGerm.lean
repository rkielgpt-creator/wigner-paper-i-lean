module
public import OvalBoundaryPair
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! Reflection of the stationary parameter and the inverse square-root
coordinate. A real trace of each Cartesian arc coordinate suffices. -/

noncomputable section
namespace Wigner.Oval
open Real Filter Topology
open scoped ComplexConjugate

def ReflectsAt (f : ℂ → ℂ) (z : ℂ) :=
  ∀ᶠ u in 𝓝 z, f (conj u) = conj (f u)

def ReflectsPair (F : ℂ → ℂ → ℂ) (t z : ℂ) :=
  ∀ᶠ p : ℂ × ℂ in 𝓝 (t,z), F (conj p.1) (conj p.2) = conj (F p.1 p.2)

variable {f c : ℂ → ℂ} {X D U : ℂ → ℂ → ℂ} {t z σ : ℂ}

theorem ReflectsAt.of_real {x : ℝ} (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ u : ℝ in 𝓝 x, (f u).im = 0) : ReflectsAt f x := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (x:ℂ)) (𝓝 (x:ℂ)) := by
    simpa using (Complex.continuous_conj.continuousAt (x := (x:ℂ))).tendsto
  have ha : AnalyticAt ℂ (conj ∘ f ∘ conj) x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ht.eventually hf.eventually_analyticAt] with y hy
    exact differentiableAt_conj_conj_iff.mpr hy.differentiableAt
  have he : (conj ∘ f ∘ conj) =ᶠ[𝓝 (x:ℂ)] f := by
    apply (ha.frequently_eq_iff_eventually_eq hf).mp
    have hT : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun _ hu => mt Complex.ofReal_inj.mp hu)
    apply hT.frequently
    apply Eventually.frequently
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with u hu
    simpa using Complex.conj_eq_iff_im.mpr hu
  filter_upwards [he] with u hu
  simpa using congrArg (conj : ℂ → ℂ) hu

theorem ReflectsPair.deriv_right (h : ReflectsPair X t z) :
    ReflectsPair (fun s => deriv (X s)) t z := by
  filter_upwards [eventually_eventually_nhds.mpr h] with p hp
  have he : (conj ∘ X (conj p.1) ∘ conj) =ᶠ[𝓝 p.2] X p.1 := by
    have ht : Tendsto (fun u => (p.1,u)) (𝓝 p.2) (𝓝 p) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [ht.eventually hp] with u hu
    change X (conj p.1) (conj u) = conj (X p.1 u) at hu
    simp [hu]
  have hd := he.deriv_eq
  rw [deriv_conj_conj] at hd
  simpa using congrArg (conj : ℂ → ℂ) hd

theorem StationaryBranch.reflects (hc : StationaryBranch X c t z)
    (ht : conj t = t) (hz : conj z = z) (hx : ReflectsPair X t z) : ReflectsAt c t := by
  have h : Tendsto (fun s => (s,c s)) (𝓝 t) (𝓝 (t,z)) := by
    simpa only [hc.base] using! (continuousAt_id.prodMk hc.joint.continuousAt).tendsto
  have hh : Tendsto (fun s => (conj s,conj (c s))) (𝓝 t) (𝓝 (t,z)) := by
    have hh' : ContinuousAt (fun s => (conj s,conj (c s))) t :=
      Complex.continuous_conj.continuousAt.prodMk
        (Complex.continuous_conj.continuousAt.comp hc.joint.continuousAt)
    simpa only [hc.base,ht,hz] using hh'.tendsto
  filter_upwards [hc.critical,h.eventually hx.deriv_right,hh.eventually hc.unique]
    with s hs hr hu
  apply hu
  exact hr.trans (by rw [hs,map_zero])

theorem StationaryBranch.inward_reflects (hc : StationaryBranch X c t z)
    (ht : conj t = t) (hz : conj z = z) (hs : conj σ = σ) (hx : ReflectsPair X t z) :
    ReflectsPair (inwardDepth X σ c) t 0 := by
  have hc' := hc.joint.continuousAt.comp (continuousAt_fst (p := (t,(0:ℂ))))
  have h : Tendsto (fun p : ℂ × ℂ => (p.1,c p.1)) (𝓝 (t,0)) (𝓝 (t,z)) := by
    simpa only [Function.comp_apply,hc.base] using! (continuousAt_fst.prodMk hc').tendsto
  have hh : Tendsto (fun p : ℂ × ℂ => (p.1,c p.1 + p.2)) (𝓝 (t,0)) (𝓝 (t,z)) := by
    simpa only [Function.comp_apply,hc.base,Pi.add_apply,add_zero] using!
      (continuousAt_fst.prodMk (hc'.add continuousAt_snd)).tendsto
  filter_upwards [h.eventually hx,hh.eventually hx,
    continuousAt_fst.eventually (hc.reflects ht hz hx)] with p hp hq he
  change X (conj p.1) (conj (c p.1)) = _ at hp
  change X (conj p.1) (conj (c p.1 + p.2)) = _ at hq
  rw [inwardDepth, inwardDepth, he, ← map_add, hp, hq, map_mul, hs, map_sub]

private theorem localRoot_conj {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    localRoot (conj a) = conj (localRoot a) := by
  simpa [localRoot,map_ofNat] using Complex.conj_cpow a (2⁻¹:ℂ) (Complex.slitPlane_arg_ne_pi ha)

theorem depthCoord_reflects (ht : conj t = t) (hD : AnalyticAt ℂ (Function.uncurry D) (t,0))
    (hz : ∀ᶠ s in 𝓝 t, D s 0 = 0 ∧ deriv (D s) 0 = 0)
    (ha : deriv (deriv (D t)) 0 / 2 ∈ Complex.slitPlane)
    (hr : ReflectsPair D t 0) : ReflectsPair (depthCoord D) t 0 := by
  have h0 : Function.uncurry (depthCoeff D) (t,0) ∈ Complex.slitPlane := by
    rw [Function.uncurry_apply_pair,depthCoeff_zero hD]
    exact ha
  have hC := (depthCoeff_joint hD).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem h0)
  have hm := depthCoeff_mul hD hz
  have hh : Tendsto (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (t,0) := by fun_prop
    simpa only [ht,map_zero] using hc.tendsto
  filter_upwards [hr,hC,hm,hh.eventually hm] with p hp hc hx hy
  by_cases hn : p.2 = 0
  · simp [depthCoord,hn]
  have he : depthCoeff D (conj p.1) (conj p.2) = conj (depthCoeff D p.1 p.2) := by
    change D (conj p.1) (conj p.2) =
      (conj p.2)^2 * depthCoeff D (conj p.1) (conj p.2) at hy
    rw [hp,hx,map_mul,map_pow] at hy
    have hne : conj p.2 ≠ 0 := by simpa using hn
    exact mul_left_cancel₀ (pow_ne_zero _ hne) hy.symm
  change depthCoeff D p.1 p.2 ∈ Complex.slitPlane at hc
  rw [depthCoord, depthCoord, he, localRoot_conj hc, map_mul]

theorem DepthInverse.reflects (hU : DepthInverse D U t) (ht : conj t = t)
    (hr : ReflectsPair (depthCoord D) t 0) : ReflectsPair U t 0 := by
  have h : Tendsto (fun p : ℂ × ℂ => (p.1,U p.1 p.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    simpa only [Function.uncurry_apply_pair,hU.zero] using!
      (continuousAt_fst.prodMk hU.joint.continuousAt).tendsto
  have hh : Tendsto (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (t,0) := by fun_prop
    simpa only [ht,map_zero] using hc.tendsto
  filter_upwards [h.eventually hr, h.eventually (hh.eventually hU.left), hU.right] with p hp hq he
  change depthCoord D (conj p.1) (conj (U p.1 p.2)) = conj (depthCoord D p.1 (U p.1 p.2)) at hp
  change U (conj p.1) (depthCoord D (conj p.1) (conj (U p.1 p.2))) = conj (U p.1 p.2) at hq
  rwa [hp, he] at hq

theorem ProjectionJet.branch_reflects {Y : ℂ → ℂ → ℂ} {κ b : ℝ}
    (hj : ProjectionJet X Y σ t z κ b) (hc : StationaryBranch X c t z)
    (hU : DepthInverse (inwardDepth X σ c) U t)
    (ht : conj t = t) (hz : conj z = z) (hs : conj σ = σ) (hx : ReflectsPair X t z) :
    ReflectsPair (branchParam c U) t 0 := by
  obtain ⟨hD,h0,he⟩ := hj.depthJet hc
  have ha : deriv (deriv (inwardDepth X σ c t)) 0 / 2 ∈ Complex.slitPlane := by
    rw [he, show ((κ*b^2:ℝ):ℂ) / 2 = ((κ*b^2/2:ℝ):ℂ) by push_cast; rfl]
    have h₁ := hj.curvature
    have h₂ := hj.speed
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have hu := hU.reflects ht (depthCoord_reflects ht hD h0 ha (hc.inward_reflects ht hz hs hx))
  filter_upwards [hu,continuousAt_fst.eventually (hc.reflects ht hz hx)] with p hp hq
  rw [branchParam,branchParam,hq,hp,map_add]

theorem StationaryBranch.value_reflects (hc : StationaryBranch X c t z)
    (ht : conj t = t) (hz : conj z = z) (hx : ReflectsPair X t z) :
    ReflectsAt (supportValue X c) t := by
  have h : Tendsto (fun s => (s,c s)) (𝓝 t) (𝓝 (t,z)) := by
    simpa only [hc.base] using! (continuousAt_id.prodMk hc.joint.continuousAt).tendsto
  filter_upwards [h.eventually hx,hc.reflects ht hz hx] with u hu he
  rw [supportValue,supportValue,he]
  exact hu

namespace PlaneArc

def RealTrace (P : PlaneArc) (r : ℝ) :=
  ∀ᶠ u : ℝ in 𝓝 r, (P.x u).im = 0 ∧ (P.y u).im = 0

theorem Contact.normal_reflects {P : PlaneArc} {r κ b : ℝ} (hj : P.Contact σ t r κ b)
    (h : P.RealTrace r) : ReflectsPair P.normal t r := by
  have hx := ReflectsAt.of_real hj.ax (h.mono fun _ hu => hu.1)
  have hy := ReflectsAt.of_real hj.ay (h.mono fun _ hu => hu.2)
  filter_upwards [continuousAt_snd.eventually hx,continuousAt_snd.eventually hy] with p hp hq
  rw [normal,normal,hp,hq,Complex.cos_conj,Complex.sin_conj,map_add,map_mul,map_mul]

end PlaneArc

#print axioms ReflectsAt.of_real
#print axioms ProjectionJet.branch_reflects
#print axioms PlaneArc.Contact.normal_reflects
end Wigner.Oval
