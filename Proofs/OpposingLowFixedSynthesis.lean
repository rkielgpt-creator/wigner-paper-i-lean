module
public import OpposingLowDyadicGains

@[expose] public section

/-! §6.8, first summation range. For each group the exact input
energy has geometric spacing 16 or 2. Fourier overlap and the
contracting commuting multiplier are used only on the output. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell

variable {a b K C R D x y l : ℝ} {s : Params} {A : Params → ℕ → Operator ℝ}
variable {w : ℕ} {i : ℤ}

theorem input_scale_ratios (hR : s.R = R) (hq : s.q = dyadic i)
    (he : s.eta = y*s.q) (hr : s.rho = x*s.eta) :
    inputScale s = (R*x^2*y^2)*(16:ℝ)^i := by
  have hd : dyadic i ^ 4 = (16:ℝ)^i := by
    rw [dyadic,← zpow_natCast,← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    norm_num
  rw [inputScale,hR,hr,he,hq,← hd]
  ring

theorem input_scale_detuning (hq : s.q = dyadic i)
    (hl : s.lambda*s.eta^2 = l) (hr : s.rho = x*s.eta) :
    inputScale s = (x^2*l)*(2:ℝ)^i := by
  rw [inputScale,hr,← hl,Params.lambda,hq,dyadic]
  ring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {B : ℤ → Operator X} {Q : ℤ → Symbol X} {U : ℤ → Data ℝ →L[ℂ] Data X}

def grouped (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator X) (Q : ℤ → Symbol X)
    (U : ℤ → Data ℝ →L[ℂ] Data X) (n : ℕ) (f : ℤ → Params) (I : Finset ℤ) :=
  ∑ i ∈ I, (synthesisOp B Q i).comp ((U i).comp (A (f i) n))

theorem EnergyBlocks.ratio_sum (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hR : 0 < R) (hx : 0 < x) (hy : 0 < y)
    (n : ℕ) (f : ℤ → Params) (I : Finset ℤ)
    (hf : ∀ i ∈ I, LargeDetuning K (f i) ∧ (f i).R = R ∧ (f i).q = dyadic i ∧
      (f i).eta = y*(f i).q ∧ (f i).rho = x*(f i).eta) :
    ‖grouped A B Q U n f I‖ ≤ D*(C*x*(8*√y))*overlapFactor w := by
  have hc := h.bound
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 16) w) h.positive.le)
  refine energy_synthesis I h.positive (S:=R*x^2*y^2) (by positivity)
    (by norm_num) hw' (fun i _ => hU i) (hB.bessel hQ) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨hs,_,_,he,hr⟩ := hf i hi
    have hb := h.ratio_bound hs n
    rw [hr,mul_div_cancel_right₀ _ hs.eta.ne',he,mul_div_cancel_right₀ _ hs.q.ne'] at hb
    exact hb
  · intro i hi
    obtain ⟨hs,hR,hq,he,hr⟩ := hf i hi
    rw [← input_scale_ratios hR hq he hr]
    exact h.input _ hs n

theorem EnergyBlocks.detuning_sum (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hx : 0 < x) (hl : 0 < l)
    (n : ℕ) (f : ℤ → Params) (I : Finset ℤ)
    (hf : ∀ i ∈ I, LargeDetuning K (f i) ∧ (f i).q = dyadic i ∧
      32*(f i).q ≤ (f i).eta ∧ (f i).lambda*(f i).eta^2 = l ∧ (f i).rho = x*(f i).eta) :
    ‖grouped A B Q U n f I‖ ≤ D*(C*x*detuneWeight l)*overlapFactor w := by
  have hc := h.bound
  have ht := detuneWeight_nonneg hl.le
  refine energy_synthesis I h.positive (S:=x^2*l) (by positivity)
    (by norm_num) hw (fun i _ => hU i) (hB.bessel hQ) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨hs,_,ht,he,hr⟩ := hf i hi
    have hb := h.detuning_bound hs n ht
    rw [hr,mul_div_cancel_right₀ _ hs.eta.ne',he] at hb
    exact hb
  · intro i hi
    obtain ⟨hs,hq,_,he,hr⟩ := hf i hi
    rw [← input_scale_detuning hq he hr]
    exact h.input _ hs n

end Flandrin.OpposingTemporal.Stationary.Low
