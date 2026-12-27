module
public import OpposingCompPhase

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {e a b c d r δ μ ε L : ℝ} {s : Params} {H : VAmplitude} {χ : ℝ → ℂ}

theorem physical_mode (hp : Panel a b c d r) (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hε : ε ≤ 1/(8*shearB e)) (hs : Shell ε L s) (hh : ChartMask a b c d H)
    (j n : ℕ) (χ : ℝ → ℂ) (p : Physical) (g : ℝ) :
    Mode n s.kappa
      (fun θ => atPhysicalG e j χ H n (withAngle s θ) p g)
      (fun θ => atPhysicalG e j χ (changed true s H) n (withAngle s θ) p g)
      (fun θ => atPhysicalG e j χ (changed false s H) n (withAngle s θ) p g) := by
  by_cases hz : H (p,g) = 0
  · have h₀ : Mode n s.kappa (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
      refine ⟨continuous_const,continuous_const,continuous_const,rfl,?_,?_⟩ <;>
        intro x <;> simp only [mul_zero,sub_zero] <;> exact hasDerivAt_const _ _
    simpa only [atPhysicalG,changed,hz,zero_mul] using h₀
  have hx : p ∈ basicBox a b c d := by by_contra h; exact hz (hh.outside h g)
  have hg : g ∈ gBand := by by_contra h; exact hz (hh.band _ _ h)
  have hu := (hp.margin.trans hp.right).le.trans hx.2.2.1
  have hw := (hp.margin.trans hp.left).le.trans hx.1.1
  let k := H (p,g) * (withG s g).tube e χ p.2.1 * (withG s g).scalar e j p.2.1
  let β := shearB e
  let ξ := frequency (1/s.R) (s.q*p.2.1)
  let t := (withG s g).time β p.2.1
  let D := diagonal β ξ t (outEnergy s p.2.2) (inEnergy s p.1)
  let w := argument β ξ t (outEnergy s p.2.2) (inEnergy s p.1)
  let α := anti s.args (p,g)
  have hn : α ≠ 0 := (factor_regular hp (hs.arg_mem hb hd hε) (p:=(p,g)) ⟨hx,hg⟩).1
  have he (J : VAmplitude) (θ : ℝ) : atPhysicalG e j χ J n (withAngle s θ) p g =
      trace n D w (J (p,g) * (withG s g).tube e χ p.2.1 * (withG s g).scalar e j p.2.1) θ := by
    change J (p,g) * (withG s g).tube e χ p.2.1 * wave (-(n:ℝ)*θ) *
      (withG s g).scalar e j p.2.1 *
      Complex.exp (Wigner.Opposing.Tube.exponent β ξ t
        ((withAngle s θ).X p.2.2) ((withAngle s θ).Y p.1)) = _
    rw [exponent_eq (zero_le_one.trans hs.R) hs.q.le hs.rho.le hu hw β ξ t θ,
      mul_right_comm _ (wave _)]
    rfl
  simp_rw [he]
  have ht (b : Bool) : changed b s H (p,g) * (withG s g).tube e χ p.2.1 *
      (withG s g).scalar e j p.2.1 = k*factor b (s.args,(p,g)) := by
    unfold changed k
    ring
  simp_rw [ht]
  exact trace_mode n D w k α _ hn (argument_eq hb hd hs (p:=p) hx.2.1 hg)

theorem physical_cont (hp : Panel a b c d r) (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hε : ε ≤ 1/(8*shearB e)) (hs : Shell ε L s) (hh : ChartMask a b c d H)
    (j n : ℕ) (hχ : ContDiff ℝ ∞ χ) :
    Continuous (fun x : ℝ × VPoint =>
      atPhysicalG e j χ H n (withAngle s x.1) x.2.1 x.2.2) := by
  have he (x : ℝ × VPoint) := nonres_exact_g_dot hp hb hd j n (χ:=χ) hh (hs.angle x.1)
    x.2.1 x.2.2
  simp_rw [he]
  exact (wave_continuous.comp (show Continuous (fun x : ℝ × VPoint => -(n:ℝ)*x.1)
    by fun_prop)).mul (nonres_joint_g_dot hp hb hd hε hs j hχ hh)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

