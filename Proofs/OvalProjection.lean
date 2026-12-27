module
public import OvalLocalChord
public import OvalStationary

@[expose] public section

/-! The projection of an analytic plane arc in the moving normal frame.
The two stationary values supply the width. The signs are +1 at the
upper end and -1 at the lower end. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology

variable {t z σ : ℂ} {X Y : ℂ → ℂ → ℂ} {c W : ℂ → ℂ} {κ b w : ℝ}

/-- Inward depth in the boundary parameter translated to the moving support. -/
def inwardDepth (X : ℂ → ℂ → ℂ) (σ : ℂ) (c : ℂ → ℂ) (s u : ℂ) :=
  σ * (X s (c s) - X s (c s + u))

def translated (Y : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (s u : ℂ) := Y s (c s + u)

def supportValue (X : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (s : ℂ) := X s (c s)

/-- The stationary branch and its value, with local uniqueness. -/
structure StationaryBranch (X : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (t z : ℂ) : Prop where
  joint : AnalyticAt ℂ c t
  base : c t = z
  value : AnalyticAt ℂ (supportValue X c) t
  critical : ∀ᶠ s in 𝓝 t, deriv (X s) (c s) = 0
  unique : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,z), deriv (X p.1) p.2 = 0 → c p.1 = p.2

/-- Data at a single point in moving normal and transverse coordinates. -/
structure ProjectionJet (X Y : ℂ → ℂ → ℂ) (σ t z : ℂ) (κ b : ℝ) : Prop where
  normal : AnalyticAt ℂ (Function.uncurry X) (t,z)
  tangent : AnalyticAt ℂ (Function.uncurry Y) (t,z)
  curvature : 0 < κ
  speed : 0 < b
  critical : deriv (X t) z = 0
  velocity : deriv (Y t) z = b
  acceleration : σ * (-deriv (deriv (X t)) z) = ((κ*b^2 : ℝ) : ℂ)

theorem ProjectionJet.stationary (hj : ProjectionJet X Y σ t z κ b) :
    ∃ c, StationaryBranch X c t z := by
  have hn : deriv (deriv (X t)) z ≠ 0 := by
    intro h
    have hp := hj.curvature
    have hb := hj.speed
    have hne : ((κ*b^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hne (by rw [← hj.acceleration, h, neg_zero, mul_zero])
  obtain ⟨c,hc,h0,hz,hu⟩ := exists_stationaryParam hj.normal hj.critical hn
  refine ⟨c,hc,h0,?_,hz,hu⟩
  have h : AnalyticAt ℂ (Function.uncurry X) (t,c t) := by rw [h0]; exact hj.normal
  exact h.fun_comp (f := fun s => (s,c s)) (analyticAt_id.prod hc)

private theorem translated_joint (hX : AnalyticAt ℂ (Function.uncurry X) (t,z))
    (hc : AnalyticAt ℂ c t) (h0 : c t = z) :
    AnalyticAt ℂ (Function.uncurry (translated X c)) (t,0) := by
  have h : AnalyticAt ℂ (Function.uncurry X) (t,c t + 0) := by rw [add_zero,h0]; exact hX
  exact h.fun_comp (f := fun p : ℂ × ℂ => (p.1,c p.1 + p.2))
    (analyticAt_fst.prod ((hc.fun_comp (x := (t,(0:ℂ))) analyticAt_fst).fun_add analyticAt_snd))

private theorem translated_deriv {f : ℂ → ℂ} {u : ℂ} (h : AnalyticAt ℂ f (z+u)) :
    deriv (fun v => f (z+v)) u = deriv f (z+u) := by
  simpa using! (h.differentiableAt.hasDerivAt.comp u ((hasDerivAt_id' u).const_add z)).deriv

private theorem inward_deriv {f : ℂ → ℂ} {u : ℂ} (h : AnalyticAt ℂ f (z+u)) :
    deriv (fun v => σ * (f z - f (z+v))) u = σ * (-deriv f (z+u)) := by
  simpa using! (((h.differentiableAt.hasDerivAt.comp u
    ((hasDerivAt_id' u).const_add z)).const_sub (f z)).const_mul σ).deriv

private theorem inward_acceleration {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) :
    deriv (deriv (fun v => σ * (f z - f (z+v)))) 0 = σ * (-deriv (deriv f) z) := by
  have ht : Tendsto (fun v => z+v) (𝓝 0) (𝓝 z) := by
    simpa using! (continuousAt_const (y := z) |>.add (continuousAt_id (x := (0:ℂ)))).tendsto
  have he : deriv (fun v => σ * (f z - f (z+v))) =ᶠ[𝓝 0]
      fun u => σ * (-deriv f (z+u)) := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with u hu
    exact inward_deriv hu
  have h' : AnalyticAt ℂ (deriv f) (z+0) := by rw [add_zero]; exact h.deriv
  rw [he.deriv_eq]
  simpa using! ((h'.differentiableAt.hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℂ)).const_add z)).neg.const_mul σ).deriv

theorem ProjectionJet.depthJet (hj : ProjectionJet X Y σ t z κ b)
    (hc : StationaryBranch X c t z) :
    AnalyticAt ℂ (Function.uncurry (inwardDepth X σ c)) (t,0) ∧
    (∀ᶠ s in 𝓝 t, inwardDepth X σ c s 0 = 0 ∧ deriv (inwardDepth X σ c s) 0 = 0) ∧
    deriv (deriv (inwardDepth X σ c t)) 0 = ((κ*b^2 : ℝ) : ℂ) := by
  have hD : AnalyticAt ℂ (Function.uncurry (inwardDepth X σ c)) (t,0) :=
    analyticAt_const.fun_mul ((hc.value.fun_comp analyticAt_fst).fun_sub
      (translated_joint hj.normal hc.joint hc.base))
  have hz : ∀ᶠ s in 𝓝 t, inwardDepth X σ c s 0 = 0 ∧ deriv (inwardDepth X σ c s) 0 = 0 := by
    have ht : Tendsto (fun s => (s,c s)) (𝓝 t) (𝓝 (t,z)) := by
      simpa only [hc.base] using! (continuousAt_id.prodMk hc.joint.continuousAt).tendsto
    filter_upwards [hc.critical,ht.eventually hj.normal.eventually_analyticAt] with s hs ha
    have h : AnalyticAt ℂ (X s) (c s+0) := by rw [add_zero]; exact ha.curry_right
    refine ⟨by simp [inwardDepth],?_⟩
    change deriv (fun v => σ * (X s (c s) - X s (c s+v))) 0 = 0
    rw [inward_deriv h,add_zero,hs,neg_zero,mul_zero]
  refine ⟨hD, hz, ?_⟩
  change deriv (deriv (fun v => σ * (X t (c t) - X t (c t+v)))) 0 = _
  have h : AnalyticAt ℂ (X t) z := hj.normal.curry_right
  rw [hc.base,inward_acceleration h,hj.acceleration]

theorem ProjectionJet.localChord (hj : ProjectionJet X Y σ t z κ b)
    (hc : StationaryBranch X c t z) (hW : AnalyticAt ℂ W t)
    (hw : 0 < w) (hwidth : W t = w) :
    ∃ U G, LocalChord (inwardDepth X σ c) (translated Y c) U G W t κ w := by
  obtain ⟨hD,hz,ha⟩ := hj.depthJet hc
  apply exists_localChord hD hz (translated_joint hj.tangent hc.joint hc.base)
    hW hj.curvature hj.speed hw ha _ hwidth
  change deriv (fun v => Y t (c t+v)) 0 = _
  have h : AnalyticAt ℂ (Y t) (z+0) := by rw [add_zero]; exact hj.tangent.curry_right
  rw [hc.base,translated_deriv h,add_zero,hj.velocity]

/-- The original, untranslated parameter for the chosen square-root branch. -/
def branchParam (c : ℂ → ℂ) (U : ℂ → ℂ → ℂ) (s v : ℂ) := c s + U s v

theorem LocalChord.projection {U G : ℂ → ℂ → ℂ}
    (h : LocalChord (inwardDepth X σ c) (translated Y c) U G W t κ w) (hs : σ^2 = 1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), X p.1 (branchParam c U p.1 p.2) =
      supportValue X c p.1 - σ*p.2^2 := by
  filter_upwards [h.inverse.depth] with p hp
  unfold branchParam supportValue
  rw [← hp, inwardDepth, ← mul_assoc, ← sq, hs, one_mul, sub_sub_cancel]

#print axioms ProjectionJet.localChord
#print axioms LocalChord.projection
end Wigner.Oval
