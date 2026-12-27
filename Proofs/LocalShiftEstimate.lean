module
public import LocalShiftInverse

@[expose] public section

/-! Two differencings and local integration by parts on a single band.
The constant records only the amplitude and inverse-vector bounds. -/

noncomputable section
namespace Wigner.SupplementPV
open Set MeasureTheory
open scoped InnerProductSpace Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def twiceShift (U : ℝ → H ≃ₗᵢ[ℂ] H) (h k : ℝ) (v : H) (t : ℝ) :=
  relativeUnitaryDot (relativeUnitaryDot U h) k t v

theorem twiceShift_cont (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ v, Continuous (fun t => U t v)) (h k : ℝ) (v : H) :
    Continuous (twiceShift U h k v) := by
  have hs (V : ℝ → H ≃ₗᵢ[ℂ] H) (hV : ∀ w, Continuous (fun t => V t w)) (a : ℝ) (w : H) :
      Continuous (fun t => relativeUnitaryDot V a t w) :=
    (stronglyContinuous_relative_joint_dot V hV w).comp (continuous_const.prodMk continuous_id)
  exact hs (relativeUnitaryDot U h) (hs U hU h) k v

def shiftLoss (P K : ℝ) : ℝ :=
  √(√(8*(8*P^4) + 16*(8*P^4)*K)) * √(√(20:ℝ)*(26/3))

variable [CompleteSpace H] {N δ K P : ℝ} {ψ : ℝ → ℂ}

theorem LocalBump.vdc (hb : LocalBump ψ P)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous (fun t => U t v))
    (hN : 0 < N) (hδ : 0 < δ) (hK : 0 ≤ K) (v : H) (hv : ‖v‖ ≤ 1)
    (hg : ∀ h k : ℝ, h ∈ Icc (-4:ℝ) 4 → k ∈ Icc (-4:ℝ) 4 →
      1 < N*|δ^3*h*k| → InverseOnWindow (twiceShift U h k v) v (δ^3*h*k) N K)
    (freq : ℝ) :
    ‖∫ t, (ψ t * shiftCharacterDot (freq*δ) t) • U t v‖ ≤
      shiftLoss P K * (1+N*δ^3)^(-1/8:ℝ) := by
  rw [shiftLoss,mul_assoc]
  apply twice_differenced_high_energy_bound_dot U hU ψ hb.cont hb.support (freq*δ)
    (N*δ^3) _ (by positivity) (by positivity) v hv
  intro h k hh hk
  have hunit (t : ℝ) : ‖twiceShift U h k v t‖ ≤ 1 := by
    rw [twiceShift,LinearIsometryEquiv.norm_map]
    exact hv
  have hmajor := (hb.double h k).majorant (twiceShift_cont U hU h k v)
    hunit hv hN hK (hg h k hh hk)
  rw [show N*|δ^3*h*k| = N*δ^3*|h| *|k| by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < δ^3)]; ring] at hmajor
  exact hmajor

#print axioms twiceShift_cont
#print axioms LocalBump.vdc
end Wigner.SupplementPV
