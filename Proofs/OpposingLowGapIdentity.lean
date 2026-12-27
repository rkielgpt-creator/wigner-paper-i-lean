module
public import OpposingLowGate

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

def tDifference (β : ℝ) (s : Params) (x : VPoint) :=
  (withG s x.2).time β x.1.2.1 -
    Wigner.Opposing.Tube.center β (s.q*x.1.2.1)

def liftArg (L : ℝ) (s : Params) : Lift := (L*(1/s.R)/(s.q*s.eta),Pars s)

theorem Domain.lift_mem (h : Domain e a b c d r δ μ δ₀ K V)
    (hs : Shell δ₀ 1 s) (hk : Scene s K) (hl : 1 ≤ L) :
    liftArg L s ∈ Icc (0:ℝ) L ×ˢ arena δ₀ K := by
  have hr := hs.R
  have hq := hs.q
  have he := hs.eta
  exact ⟨⟨by change 0 ≤ L*(1/s.R)/(s.q*s.eta); positivity,
    (div_le_iff₀ (mul_pos hq he)).mpr (mul_le_mul_of_nonneg_left hs.lower (by positivity))⟩,h.params hs hk⟩

theorem Domain.gap_eq (h : Domain e a b c d r δ μ δ₀ K V)
    (hs : Shell δ₀ L s) (hk : Scene s K) {x : VPoint} (hx : x ∈ maskBox a b c d) :
    tDifference (shearB e) s x =
      s.q*s.eta*gap (shearB e) (Pars s,x) := by
  let z := x.1.2.1
  let t := (withG s x.2).time (shearB e) z
  let T := Wigner.Opposing.Tube.center (shearB e) (s.q*z)
  have hb := h.band.base
  have hw := weight_time_smooth h.band (h.args (h.params hs hk) hx.1 hx.2).1
  have ht : 0 < t := hw.2.1
  have hT : 0 < T := by unfold T Wigner.Opposing.Tube.center; positivity
  have he : t^2/4 = 1+shearB e*(s.q*z)^2+2*shearB e*(s.q*z)*(s.eta*x.2) := hw.2.2
  have hi : T^2/4 = 1+shearB e*(s.q*z)^2 := by
    rw [show T = 2*√(1+shearB e*(s.q*z)^2) from rfl,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  change t-T = s.q*s.eta*(8*shearB e*z*x.2/(t+T))
  rw [← mul_div_assoc,eq_div_iff (add_pos ht hT).ne']
  linear_combination 4*he - 4*hi

/-- The two central deletions, the small relative detuning cutoff and
the compact retained energy cutoff in the original tube variables. -/
def remainingMask (β c₀ L : ℝ) (ζ : ℝ → ℂ) (E : Plane → ℂ)
    (H : VAmplitude) (s : Params) (x : VPoint) :=
  H x * ((1-ζ (s.q*x.1.2.1/(1/s.R))) *
    (1-ζ (tDifference β s x/(L*(1/s.R)))) *
    ζ (tDifference β s x/(c₀*(s.q*x.1.2.1))) *
    E (x.1.2.2,s.rho^2*x.1.1))

theorem Domain.mask_eq (h : Domain e a b c d r δ μ δ₀ K V)
    (hs : Shell δ₀ 1 s) (hk : Scene s K) (hl : 1 ≤ L) (hh : ChartMask a b c d H)
    (hc : 0 < c₀) (ζ : ℝ → ℂ) (E : Plane → ℂ) :
    remainingMask (shearB e) c₀ L ζ E H s =
      fun x => H x * profile (shearB e) c₀ ζ E (liftArg L s,x) := by
  funext x
  by_cases hz : H x = 0
  · simp only [remainingMask,hz,zero_mul]
  have hx : x ∈ maskBox a b c d := by
    refine ⟨?_,?_⟩
    · by_contra hn
      exact hz (hh.outside hn _)
    · by_contra hn
      exact hz (hh.band _ _ hn)
  have hq := hs.q
  have hr := hs.R
  have he := hs.eta
  have hz' : 0 < x.1.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1.2.1.1
  let D := gap (shearB e) (Pars s,x)
  have ha : (1/s.R)/s.q ≠ 0 := by positivity
  have hb : L*(1/s.R)/(s.q*s.eta) ≠ 0 := by positivity
  rw [remainingMask,h.gap_eq hs hk hx]
  change H x * ((1-ζ (s.q*x.1.2.1/(1/s.R))) *
    (1-ζ (s.q*s.eta*D/(L*(1/s.R)))) *
    ζ (s.q*s.eta*D/(c₀*(s.q*x.1.2.1))) * E _) =
    H x * (exterior ζ ((1/s.R)/s.q,x.1.2.1) *
      exterior ζ (L*(1/s.R)/(s.q*s.eta),D) * ζ (s.eta*D/(c₀*x.1.2.1)) *
      E (x.1.2.2,s.rho^2*x.1.1))
  simp only [exterior,ite_eq_right ha,ite_eq_right hb]
  rw [show s.q*x.1.2.1/(1/s.R) = x.1.2.1/((1/s.R)/s.q) by field_simp,
    show s.q*s.eta*D/(L*(1/s.R)) = D/(L*(1/s.R)/(s.q*s.eta)) by field_simp,
    show s.q*s.eta*D/(c₀*(s.q*x.1.2.1)) = s.eta*D/(c₀*x.1.2.1) by field_simp]

end Flandrin.OpposingTemporal.Stationary.Low
