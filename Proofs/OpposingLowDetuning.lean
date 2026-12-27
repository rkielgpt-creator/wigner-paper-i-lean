module
public import OpposingLowCriticalEstimate
public import OpposingLowOscIntegral

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {f : ι → Params} {H : ι → Amp}

abbrev VPoint := Physical × ℝ
abbrev VAmplitude := VPoint → ℂ

def Params.speed (s : Params) := √(s.lambda*s.eta^2)

def packetV (V : ℝ) (s : Params) (F : VAmplitude) : Amp :=
  fun z W U => normalized (-V) V s.speed F (W,z,U)

def interiorBox (a b c d : ℝ) : Set Physical := Ioo a b ×ˢ (Icc (1/2:ℝ) 2 ×ˢ Ioo c d)

structure Localized (a b c d V : ℝ) (F : ι → VAmplitude) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (F i)
  control : Control (basicBox a b c d ×ˢ [[-V,V]]) F
  support : ∀ i, ∃ S : Set Physical, IsClosed S ∧ S ⊆ interiorBox a b c d ∧
    ∀ x ∉ S, ∀ v ∈ [[-V,V]], F i (x,v) = 0

theorem Localized.cutoffs {F : ι → VAmplitude} {V : ℝ} (h : Localized a b c d V F)
    (f : ι → Params) : Cutoffs a b c d (fun i => packetV V (f i) (F i)) := by
  have hs : IsCompact (basicBox a b c d) := isCompact_Icc.prod (box.compact _ _ _ _)
  refine ⟨osc_control hs (fun i => (f i).speed) h.smooth h.control,?_⟩
  intro i
  obtain ⟨S,hS,hi,hv⟩ := h.support i
  refine (closure_minimal ?_ hS).trans hi
  intro x hx
  by_contra hh
  apply hx
  change normalized (-V) V (f i).speed (F i) x = 0
  have he : ∫ v in -V..V, F i (x,v)*chirp ((f i).speed*v) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=-V) (b:=V)]
    exact intervalIntegral.integral_congr fun v hy => by simp only [hv x hh v hy,zero_mul]
  rw [normalized,he,mul_zero]

def resonance (β V : ℝ) (s : Params) (F : VAmplitude) (U W : ℝ) :=
  (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2,
    (∫ v in -V..V, F ((W,z,U),v)*wave (s.lambda*s.eta^2*v^2)) *
      wave (phaseCriticalValue β (s.q*z) s.R (s.R*U) (s.R*(s.q^2*s.rho^2*W)) s.theta)

theorem resonance_eq {s : Params} {L : ℝ} (hs : Shell δ L s) (V β : ℝ) (F : VAmplitude) :
    resonance β V s F = criticalKernel β s (packetV V s F) := by
  have hl : 0 < s.lambda := mul_pos (zero_lt_one.trans_le hs.R) hs.q
  have he := hs.eta
  have hn : (s.speed:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold Params.speed; positivity)
  have hc (v : ℝ) : chirp (s.speed*v) = wave (s.lambda*s.eta^2*v^2) := by
    rw [chirp,mul_pow,Params.speed,Real.sq_sqrt (by positivity)]
  funext U W
  unfold resonance criticalKernel packetV normalized
  simp only [hc,mul_assoc ((s.speed):ℂ),intervalIntegral.integral_const_mul]
  change _ = (s.speed:ℂ)⁻¹ * (_ * ((s.speed:ℂ)*_))
  rw [mul_left_comm (s.speed:ℂ)⁻¹,inv_mul_cancel_left₀ hn]

theorem resonant_bound (hp : Panel a b c d r) (hb : 0 < β) :
    ∃ δ, 0 < δ ∧ ∀ (ι : Type) (L V : ℝ) (f : ι → Params) (F : ι → VAmplitude),
      (∀ i, Shell δ L (f i)) → (∀ i, (f i).rho ≤ δ) → Localized a b c d V F →
      ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (resonance β V (f i) (F i)) (C*((f i).rho/(f i).eta)) := by
  obtain ⟨δ,hδ,h⟩ := critical_estimate hp hb
  refine ⟨δ,hδ,?_⟩
  intro ι L V f F hs hr hf
  obtain ⟨C,hC,hb'⟩ := h ι L f _ hs hr (hf.cutoffs f)
  exact ⟨C,hC,fun i => by rw [resonance_eq (hs i)]; exact hb' i⟩

end Flandrin.OpposingTemporal.Stationary.Low
