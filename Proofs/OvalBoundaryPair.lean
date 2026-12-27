module
public import OvalProjection

@[expose] public section

/-! Two complexified plane boundary arc germs, given in Cartesian coordinates.
The curvature input is the signed velocity-acceleration determinant divided by
speed cubed. The normal acceleration, moving critical points, width and two
joint chord factors are conclusions. -/

noncomputable section
namespace Wigner.Oval
open Real Filter Topology

structure PlaneArc where
  x : ℂ → ℂ
  y : ℂ → ℂ

namespace PlaneArc

def normal (P : PlaneArc) (s z : ℂ) := Complex.cos s * P.x z + Complex.sin s * P.y z

def transverse (P : PlaneArc) (s z : ℂ) := Complex.cos s * P.y z - Complex.sin s * P.x z

def turningDet (P : PlaneArc) (z : ℂ) :=
  deriv P.x z * deriv (deriv P.y) z - deriv P.y z * deriv (deriv P.x) z

/-- The arc is parametrized with velocity in the positive transverse
direction at the point of tangency. The sign is +1 at the maximum and
-1 at the minimum. No moving support parameter is supplied. -/
structure Contact (P : PlaneArc) (σ t z : ℂ) (κ b : ℝ) : Prop where
  ax : AnalyticAt ℂ P.x z
  ay : AnalyticAt ℂ P.y z
  curvature : 0 < κ
  speed : 0 < b
  tangent : Complex.cos t * deriv P.x z + Complex.sin t * deriv P.y z = 0
  oriented : Complex.cos t * deriv P.y z - Complex.sin t * deriv P.x z = b
  turning : σ * P.turningDet z = ((κ * b^3 : ℝ) : ℂ)

variable {P : PlaneArc} {σ t z : ℂ} {κ b : ℝ}

private theorem normal_deriv (hx : AnalyticAt ℂ P.x z) (hy : AnalyticAt ℂ P.y z) :
    deriv (P.normal t) z = Complex.cos t * deriv P.x z + Complex.sin t * deriv P.y z :=
  ((hx.differentiableAt.hasDerivAt.const_mul (Complex.cos t)).add
    (hy.differentiableAt.hasDerivAt.const_mul (Complex.sin t))).deriv

private theorem transverse_deriv (hx : AnalyticAt ℂ P.x z) (hy : AnalyticAt ℂ P.y z) :
    deriv (P.transverse t) z = Complex.cos t * deriv P.y z - Complex.sin t * deriv P.x z :=
  ((hy.differentiableAt.hasDerivAt.const_mul (Complex.cos t)).sub
    (hx.differentiableAt.hasDerivAt.const_mul (Complex.sin t))).deriv

private theorem normal_second (hx : AnalyticAt ℂ P.x z) (hy : AnalyticAt ℂ P.y z) :
    deriv (deriv (P.normal t)) z =
      Complex.cos t * deriv (deriv P.x) z + Complex.sin t * deriv (deriv P.y) z := by
  have he : deriv (P.normal t) =ᶠ[𝓝 z] fun u =>
      Complex.cos t * deriv P.x u + Complex.sin t * deriv P.y u := by
    filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt] with u h₁ h₂
    exact normal_deriv h₁ h₂
  rw [he.deriv_eq]
  exact ((hx.deriv.differentiableAt.hasDerivAt.const_mul (Complex.cos t)).add
    (hy.deriv.differentiableAt.hasDerivAt.const_mul (Complex.sin t))).deriv

private theorem frame_determinant (C S a b d e : ℂ) (h : C^2 + S^2 = 1) :
    (C*a + S*b) * (C*e - S*d) - (C*b - S*a) * (C*d + S*e) = a*e - b*d := by
  linear_combination (a*e - b*d) * h

theorem Contact.projectionJet (h : P.Contact σ t z κ b) :
    ProjectionJet P.normal P.transverse σ t z κ b := by
  have hx : AnalyticAt ℂ (fun q : ℂ × ℂ => P.x q.2) (t,z) := h.ax.fun_comp analyticAt_snd
  have hy : AnalyticAt ℂ (fun q : ℂ × ℂ => P.y q.2) (t,z) := h.ay.fun_comp analyticAt_snd
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.cos q.1) (t,z) :=
    Complex.analyticAt_cos.fun_comp analyticAt_fst
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.sin q.1) (t,z) :=
    Complex.analyticAt_sin.fun_comp analyticAt_fst
  refine ⟨(hc.fun_mul hx).fun_add (hs.fun_mul hy), (hc.fun_mul hy).fun_sub (hs.fun_mul hx),
    h.curvature, h.speed, (normal_deriv h.ax h.ay).trans h.tangent,
    (transverse_deriv h.ax h.ay).trans h.oriented, ?_⟩
  have hd := frame_determinant _ _ (deriv P.x z) (deriv P.y z)
    (deriv (deriv P.x) z) (deriv (deriv P.y) z) (Complex.cos_sq_add_sin_sq t)
  rw [h.tangent, h.oriented, zero_mul, zero_sub] at hd
  have he := h.turning
  unfold turningDet at he
  rw [← hd] at he
  rw [normal_second h.ax h.ay]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.speed.ne')
  push_cast at he ⊢
  linear_combination he

end PlaneArc

def projectedWidth (P Q : PlaneArc) (c d : ℂ → ℂ) (s : ℂ) :=
  supportValue P.normal c s - supportValue Q.normal d s

/-- Local moving projection endpoints and chord germs from two contacts,
with no assumed width germ or assumed change of boundary parameter. -/
theorem exists_boundaryPair {P Q : PlaneArc} {t p q : ℂ} {k l b d w : ℝ}
    (hP : P.Contact 1 t p k b) (hQ : Q.Contact (-1) t q l d)
    (hw : 0 < w) (hgap : P.normal t p - Q.normal t q = w) :
    ∃ c e U G V H,
      StationaryBranch P.normal c t p ∧ StationaryBranch Q.normal e t q ∧
      AnalyticAt ℂ (projectedWidth P Q c e) t ∧ projectedWidth P Q c e t = w ∧
      LocalChord (inwardDepth P.normal 1 c) (translated P.transverse c)
        U G (projectedWidth P Q c e) t k w ∧
      LocalChord (inwardDepth Q.normal (-1) e) (translated Q.transverse e)
        V H (projectedWidth P Q c e) t l w := by
  obtain ⟨c,hc⟩ := hP.projectionJet.stationary
  obtain ⟨e,he⟩ := hQ.projectionJet.stationary
  have hW : AnalyticAt ℂ (projectedWidth P Q c e) t := hc.value.fun_sub he.value
  have hw0 : projectedWidth P Q c e t = w := by
    rw [projectedWidth, supportValue, supportValue, hc.base, he.base, hgap]
  obtain ⟨U,G,hG⟩ := hP.projectionJet.localChord hc hW hw hw0
  obtain ⟨V,H,hH⟩ := hQ.projectionJet.localChord he hW hw hw0
  exact ⟨c,e,U,G,V,H,hc,he,hW,hw0,hG,hH⟩

#print axioms PlaneArc.Contact.projectionJet
#print axioms exists_boundaryPair
end Wigner.Oval
