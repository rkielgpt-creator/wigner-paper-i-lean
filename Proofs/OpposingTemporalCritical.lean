module
public import OpposingTemporalCriticalRatio

@[expose] public section

/-!
Algebra at the critical point for the temporal phase. The five coefficient
jets along the branch are a_z, c_z, D₂, φ_UU and φ_UW / ρ². The first two
equations result from differentiating the critical equations in the Fourier
frequency. The third differentiates Ψ_W in that frequency.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

structure Critical (a b μ M ρ : ℝ) (J A C D E H : TwoJet) : Prop where
  bounds : ∀ w ∈ [[a,b]], A.bounded M w ∧ C.bounded M w ∧ D.bounded M w ∧
    E.bounded M w ∧ H.bounded M w
  slopes : ∀ w ∈ [[a,b]], μ ≤ A.val w ∧ μ ≤ C.val w
  small : ∀ w ∈ [[a,b]], |D.val w*E.val w| ≤ μ^2/2 ∧ |D.val w*H.val w| ≤ μ^2/2
  equations : ∀ w, ∃ Z U : ℝ,
    -D.val w*Z-A.val w*U = 0 ∧ -A.val w*Z+E.val w*U = 1 ∧
    J.val w = -C.val w*ρ^2*Z + H.val w*ρ^2*U

variable {a b μ M ρ w : ℝ} {J A C D E H : TwoJet}

theorem Critical.identity (h : Critical a b μ M ρ J A C D E H) (w : ℝ) :
    J.val w * ((A.times A).add (D.times E)).val w =
      ρ^2 * ((A.times C).add (D.times H)).val w := by
  obtain ⟨Z,U,hZ,hU,hJ⟩ := h.equations w
  simp only [TwoJet.times,TwoJet.add,hJ]
  linear_combination ρ^2*(C.val w*E.val w-A.val w*H.val w)*hZ +
    ρ^2*(A.val w*C.val w+D.val w*H.val w)*hU

theorem Critical.bound (h : Critical a b μ M ρ J A C D E H)
    (hμ : 0 < μ) (hM : 0 < M) (hw : w ∈ [[a,b]]) :
    (μ^2/2)/(8*M^2)*ρ^2 ≤ |J.val w| ∧
    |J.d w| ≤ ratioCost (μ^2/2) (8*M^2)*ρ^2 ∧
    |J.dd w| ≤ ratioCost (μ^2/2) (8*M^2)*ρ^2 := by
  obtain ⟨ha,hc,hd,he,hh⟩ := h.bounds w hw
  obtain ⟨ha',hc'⟩ := h.slopes w hw
  obtain ⟨he',hh'⟩ := h.small w hw
  refine ratio_bounds (by positivity) (by positivity)
    (ha.cross hc hd hh) (ha.cross ha hd he) ?_ ?_ h.identity
  · simp only [TwoJet.times,TwoJet.add]
    nlinarith only [mul_le_mul ha' hc' hμ.le (hμ.le.trans ha'),(abs_le.mp hh').1]
  · simp only [TwoJet.times,TwoJet.add]
    nlinarith only [pow_le_pow_left₀ hμ.le ha' 2,(abs_le.mp he').1]

def branch (a b μ M ρ R : ℝ) (q u v : ℝ → ℝ → ℝ) :=
  ∀ x ∈ band R, ∃ J A C D E H : TwoJet, Critical a b μ M ρ J A C D E H ∧
    ∀ w, HasDerivAt (fun s => q s w) (J.val w) x ∧
      HasDerivAt (fun s => u s w) (J.d w) x ∧ HasDerivAt (fun s => v s w) (J.dd w) x

variable {c d z₀ z₁ R N F L p K B G x x' : ℝ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {A₀ : ℝ → ℝ → ℝ → ℂ}
    {y : ℝ → ℝ → Plane} {Ψ q u v : ℝ → ℝ → ℝ}

theorem branch.mixed (h : branch a b μ M ρ R q u v)
    (hμ : 0 < μ) (hM : 0 < M) (hx : x ∈ band R) (hx' : x' ∈ band R) :
    mixed a b ((μ^2/2)/(8*M^2)) (ratioCost (μ^2/2) (8*M^2)) ρ x x' q u v := by
  intro w hw s hs
  have hs' : s ∈ band R :=
    ⟨(le_min hx.1 hx'.1).trans hs.1,hs.2.trans (max_le hx.2 hx'.2)⟩
  obtain ⟨J,A,C,D,E,H,hc,hj⟩ := h s hs'
  obtain ⟨hd,hu,hv⟩ := hj w
  refine ⟨hd.differentiableAt,hu.differentiableAt,hv.differentiableAt,?_⟩
  rw [hd.deriv,hu.deriv,hv.deriv]
  exact hc.bound hμ hM hw

theorem temporal_refined (h : Physical a b c d z₀ z₁ R N F L p ρ Θ A₀)
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hG : 0 ≤ G) (hμ : 0 < μ) (hM : 0 < M)
    (hf : ∀ s ∈ band R, ∃ U V Q T,
      Frame a b (box c d z₀ z₁) p K B F G (phi Θ s) (entry A₀) (y s) (Ψ s) U V Q T)
    (hj : ∀ s ∈ band R, phaseJet a b (Ψ s) (q s) (u s) (v s))
    (hc : branch a b μ M ρ R q u v)
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ A₀) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ A₀) f) ≤
      refinedCost a b c d z₀ z₁ R N F K B G ((μ^2/2)/(8*M^2))
        (ratioCost (μ^2/2) (8*M^2)) * √p * ‖f‖ :=
  direct_refined h hK hB hG (by positivity) (ratioCost.nonneg (by positivity) (by positivity))
    hf hj (fun _ hx _ hx' => hc.mixed hμ hM hx hx') f

#print axioms temporal_refined
end Flandrin.OpposingTemporal.Stationary
