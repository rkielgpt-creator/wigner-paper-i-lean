module
public import OpposingLowFieldSynthesis

@[expose] public section

/-! Fixed-ratio and fixed-detuning bounds simultaneously in all the angular variables. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small (Four)

variable {ι : Type*}
variable {a b K C R D : ℝ} {A : Params → ℕ → Operator ℝ}
variable {w : ℕ} {k m : ℤ}
variable {B : ℤ → Operator Four} {Q : ℤ → Symbol Four}
variable {P : Finset ι} {G : ι → TubeAngularL2} {v : ι → Data ℝ}

variable {x y l : ℝ}

def fieldGroup (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator Four) (Q : ℤ → Symbol Four)
    (P : Finset ι) (G : ι → TubeAngularL2) (v : ι → Data ℝ) (n : ι → ℕ)
    (f : ℤ → Params) (I : Finset ℤ) :=
  ∑ i ∈ I, synthesisOp B Q i (liftedField P G (fun l => A (f i) (n l+1) (v l)))

theorem EnergyBlocks.ratio_field (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hR : 0 < R) (hx : 0 < x) (hy : 0 < y)
    (n : ι → ℕ) (f : ℤ → Params) (I : Finset ℤ)
    (hf : ∀ i ∈ I, LargeDetuning K (f i) ∧ (f i).R = R ∧ (f i).q = dyadic i ∧
      (f i).eta = y*(f i).q ∧ (f i).rho = x*(f i).eta) :
    ‖fieldGroup A B Q P G v n f I‖ ≤ D*(C*x*(8*√y))*overlapFactor w*‖liftedField P G v‖ := by
  have hc := h.bound
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 16) w) h.positive.le)
  refine hoG.field_synthesis hpv I h.positive (S:=R*x^2*y^2) (by positivity)
    (by norm_num) hw' (A:=fun i l => A (f i) (n l+1)) (hB.bessel hQ) (by positivity) ?_ ?_
  · intro i hi l'
    obtain ⟨hs,_,_,he,hr⟩ := hf i hi
    have hb := h.ratio_bound hs (n l'+1)
    rw [hr,mul_div_cancel_right₀ _ hs.eta.ne',he,mul_div_cancel_right₀ _ hs.q.ne'] at hb
    exact hb
  · intro i hi l'
    obtain ⟨hs,hR,hq,he,hr⟩ := hf i hi
    rw [← input_scale_ratios hR hq he hr]
    exact h.input _ hs (n l'+1)

theorem EnergyBlocks.detuning_field (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hx : 0 < x) (hl : 0 < l)
    (n : ι → ℕ) (f : ℤ → Params) (I : Finset ℤ)
    (hf : ∀ i ∈ I, LargeDetuning K (f i) ∧ (f i).q = dyadic i ∧
      32*(f i).q ≤ (f i).eta ∧ (f i).lambda*(f i).eta^2 = l ∧ (f i).rho = x*(f i).eta) :
    ‖fieldGroup A B Q P G v n f I‖ ≤ D*(C*x*detuneWeight l)*overlapFactor w*‖liftedField P G v‖ := by
  have hc := h.bound
  have ht := detuneWeight_nonneg hl.le
  refine hoG.field_synthesis hpv I h.positive (S:=x^2*l) (by positivity)
    (by norm_num) hw (A:=fun i l => A (f i) (n l+1)) (hB.bessel hQ) (by positivity) ?_ ?_
  · intro i hi l'
    obtain ⟨hs,_,ht,he,hr⟩ := hf i hi
    have hb := h.detuning_bound hs (n l'+1) ht
    rw [hr,mul_div_cancel_right₀ _ hs.eta.ne',he] at hb
    exact hb
  · intro i hi l'
    obtain ⟨hs,hq,_,he,hr⟩ := hf i hi
    rw [← input_scale_detuning hq he hr]
    exact h.input _ hs (n l'+1)

end Flandrin.OpposingTemporal.Stationary.Low
