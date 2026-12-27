module
public import ChordBody
public import ChordNormal
public import ChordSupport

@[expose] public section

/-!
# Positive curvature gives supporting lines for the filled polar curve

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, bounded planar team's
strip.tex at 5c22cd01, lines 68-72. The increasing normal angle gives a
supporting line in every radial direction.
-/
open Set Real Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

private lemma project_scaled (u a θ : ℝ) :
    lineProjection a ((u : ℂ) * circleMap 0 1 θ) = u * cos (θ - a) := by
  simp [lineProjection, circleMap_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_sub]
  ring

private lemma radial_membership {f : ℂ → ℂ} {z : ℂ}
    (h : ‖z‖ ≤ (f z.arg).re) (hp : 0 < (f z.arg).re) : z ∈ radialBody f := by
  refine ⟨z.arg,‖z‖ / (f z.arg).re,⟨div_nonneg (norm_nonneg _) hp.le,
    (div_le_one hp).mpr h⟩,?_⟩
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne',
    circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_mul_exp_arg_mul_I]

theorem convex_of_polar_curvature {f : ℂ → ℂ} (hp : Function.Periodic f (2 * π)) :
    let r := fun t : ℝ => (f t).re
    Differentiable ℝ r → Differentiable ℝ (deriv r) →
    (∀ t, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) →
    Convex ℝ (radialBody f) ∧
      (range (polarPoint f) = frontier (radialBody f) → StrictConvex ℝ (radialBody f)) := by
  intro r h hd hc
  have hper : Function.Periodic r (2 * π) := by
    intro x
    simp only [r,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [hp]
  let α := normalAngle r
  have hco (θ : ℝ) : 0 < cos (θ - α θ) := by
    simp only [α,normalAngle,sub_sub_cancel]
    exact cos_arctan_pos _
  have support (θ : ℝ) (z : ℂ) (hz : z ∈ radialBody f) :
      lineProjection (α θ) z ≤ r θ * cos (θ - α θ) ∧
      (lineProjection (α θ) z = r θ * cos (θ - α θ) → z = polarPoint f θ) := by
    let g := fun x => r x * cos (x - α θ)
    have hg : Function.Periodic g (2 * π) := by
      intro x
      unfold g
      rw [hper x,add_sub_right_comm,cos_add_two_pi]
    obtain ⟨x,u,hu,rfl⟩ := hz
    obtain ⟨hx,heq⟩ := normal_maximum_eq (θ := θ) hg (normal_increasing h hd hc)
      (normal_period hper) (fun y => normal_deriv h (hc y).1 (α θ)) x
    have hpos : 0 < g θ := mul_pos (hc θ).1 (hco θ)
    have ht : lineProjection (α θ) ((u : ℂ) * polarPoint f x) = u * g x := by
      rw [polarPoint,← mul_assoc,← Complex.ofReal_mul,project_scaled,mul_assoc]
    rw [ht]
    refine ⟨(mul_le_mul_of_nonneg_left hx hu.1).trans (mul_le_of_le_one_left hpos.le hu.2),?_⟩
    intro he
    have hu' : u = 1 := hu.2.eq_or_lt.resolve_right fun hlt =>
      ((mul_le_mul_of_nonneg_left hx hu.1).trans_lt
        (mul_lt_of_lt_one_left hpos hlt)).ne he
    rw [hu',one_mul] at he
    rw [hu',Complex.ofReal_one,one_mul,heq he _ (periodic_polarPoint hp)]
  have hconv : Convex ℝ (radialBody f) := by
    intro x hx y hy a b ha hb hab
    let z := a • x + b • y
    let θ := z.arg
    apply radial_membership _ (hc θ).1
    apply le_of_mul_le_mul_right _ (hco θ)
    change ‖z‖ * cos (θ - α θ) ≤ r θ * cos (θ - α θ)
    have he : (‖z‖ : ℂ) * circleMap 0 1 θ = z := by
      simp [θ, circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
    rw [← project_scaled,he]
    have hlin : lineProjection (α θ) z =
        a * lineProjection (α θ) x + b * lineProjection (α θ) y := by
      simp only [lineProjection,z,Complex.add_re,Complex.add_im,Complex.real_smul,
        Complex.re_ofReal_mul,Complex.im_ofReal_mul]
      ring
    rw [hlin]
    exact (add_le_add (mul_le_mul_of_nonneg_left (support θ x hx).1 ha)
      (mul_le_mul_of_nonneg_left (support θ y hy).1 hb)).trans
      (by rw [← add_mul,hab,one_mul])
  -- Adapted from Account 5's exposed-point argument in StrictEndpoint.lean.
  refine ⟨hconv,?_⟩
  intro he x hx y hy hxy a b ha hb hab
  by_contra hi
  have hm := hconv hx hy ha.le hb.le hab
  have hz : a • x + b • y ∈ frontier (radialBody f) :=
    ⟨subset_closure hm, hi⟩
  rw [← he] at hz
  obtain ⟨θ,hθ⟩ := hz
  obtain ⟨lx,ex⟩ := support θ x hx
  obtain ⟨ly,ey⟩ := support θ y hy
  have hl : a * lineProjection (α θ) x + b * lineProjection (α θ) y =
      r θ * cos (θ - α θ) := by
    rw [← project_scaled (r θ),show (r θ : ℂ) * circleMap 0 1 θ = polarPoint f θ from rfl,hθ]
    simp only [lineProjection,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  have hh := congrArg (fun c => c * (r θ * cos (θ - α θ))) hab
  have h₁ := lx.eq_or_lt.resolve_right fun hlt => by
    linarith only [hl,hh,mul_lt_mul_of_pos_left hlt ha,mul_le_mul_of_nonneg_left ly hb.le]
  have h₂ := ly.eq_or_lt.resolve_right fun hlt => by
    linarith only [hl,hh,mul_lt_mul_of_pos_left hlt hb,mul_le_mul_of_nonneg_left lx ha.le]
  exact hxy ((ex h₁).trans (ey h₂).symm)

#print axioms convex_of_polar_curvature
end Wigner.Strip.Chord
