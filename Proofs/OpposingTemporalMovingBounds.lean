module
public import OpposingTemporalMoving

@[expose] public section

/-!
The differentiated centered amplitudes are uniformly bounded after
integration, with the required factors 1, p and p². All assumptions are
bounds on physical derivatives and on the growth of the physical gradient.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval

def movingCost (K B C D : ℝ) := stationaryCost (1+K) B 8 * derivativeCost C (D*(1+K)^2)

structure LocalData (S : Set Plane) (p K B C D : ℝ) (P : Plane → ℝ) (y : Plane)
    (A U V Q R : Scalar) : Prop where
  smooth : regular S B 8 P
  growth : ∀ z ∈ S, ‖z-y‖ ≤ K*size P z
  amp : Jet S p 8 C A
  amp₁ : Jet S p 8 (C*p) U
  amp₂ : Jet S p 8 (C*p^2) V
  phase₁ : Jet S 1 8 D Q
  phase₂ : Jet S 1 8 D R
  quad₁ : quadratic S y D Q
  quad₂ : quadratic S y D R

variable {S : Set Plane} {a b K B C D p L : ℝ}

theorem movingCost.nonneg (K : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ movingCost K B C D :=
  mul_nonneg (stationaryCost.nonneg (zero_le_one.trans hB) _ _)
    (hC.trans (derivativeCost.le hC (by positivity)))

theorem differentiated_bounds {P : Plane → ℝ} {y : Plane} {A U V Q R : Scalar}
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hK : 0 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : IsCompact S) (hA : Function.support A ⊆ S)
    (hU : Function.support U ⊆ S) (hV : Function.support V ⊆ S)
    (h : LocalData S p K B C D P y A U V Q R) (ψ : ℝ) :
    let E := wave ∘ scaledPhase L y ψ P
    let F := scaledAmp L y A
    let G := scaledAmp L y U
    let H := scaledAmp L y V
    let X := dilate (√L) y L Q
    let Y := dilate (√L) y L R
    ‖∫ z, E z * F z‖ ≤ movingCost K B C D ∧
    ‖∫ z, E z * first F G X z‖ ≤ movingCost K B C D*p ∧
    ‖∫ z, E z * second F G H X Y z‖ ≤ movingCost K B C D*p^2 := by
  intro E F G H X Y
  obtain ⟨hL',hpr⟩ := root_scale hp hL
  have hl := lt_of_lt_of_le zero_lt_one hL'
  have hr := Real.sqrt_pos.mpr hl
  have hp' := zero_le_one.trans hp
  have hk : 1 ≤ 1+K := le_add_of_nonneg_right hK
  let T := affine (√L) y ⁻¹' S
  let W := scaleWeight P (√L) y
  have hw : ∀ z ∈ T, 1 ≤ W z := fun _ _ => weight.one_le _ _ _
  have hg := centered_growth hr hK h.growth
  have hsF := (scaled_support hl hs hA y).2
  have hsG := (scaled_support hl hs hU y).2
  have hsH := (scaled_support hl hs hV y).2
  obtain ⟨h₀,h₁,h₂⟩ := derivative_sym hC (by positivity) hp hw
    (h.amp.amp hC hp' hpr hr y hw)
    (h.amp₁.amp (by positivity) hp' hpr hr y hw)
    (h.amp₂.amp (by positivity) hp' hpr hr y hw)
    (h.quad₁.scaled hk hL' hD hw hg h.phase₁)
    (h.quad₂.scaled hk hL' hD hw hg h.phase₂)
  have HB (f : Scalar) (c : ℝ) (hc : 0 ≤ c) (hf : Sym T W 4 c 8 f) (ht : tsupport f ⊆ T) :
      ‖∫ z, E z * f z‖ ≤ stationaryCost (1+K) B 8 * c :=
    scaled_bound hL' (by positivity) hB hc h.smooth hg hf
      (HasCompactSupport.of_support_subset_isCompact (affine_compact hr y hs)
        ((subset_tsupport f).trans ht)) ht
  have hd := hC.trans (derivativeCost.le hC (by positivity : 0 ≤ D*(1+K)^2))
  refine ⟨HB F _ hd h₀ hsF,?_,?_⟩
  · rw [movingCost,mul_assoc]
    exact HB _ _ (by positivity) h₁ (first_support hsF hsG X)
  · rw [movingCost,mul_assoc]
    exact HB _ _ (by positivity) h₂ (second_support hsF hsG hsH X Y)

structure Frame (a b : ℝ) (S : Set Plane) (p K B C D : ℝ)
    (P : RealFamily) (A : Family) (y : ℝ → Plane) (ψ : ℝ → ℝ)
    (U V Q R : Family) : Prop where
  center : Continuous y
  value : Continuous ψ
  phase : Continuous (Function.uncurry P)
  amp : joint A
  amp₁ : joint U
  amp₂ : joint V
  phase₁ : joint Q
  phase₂ : joint R
  derivA : frameDeriv y A U
  derivU : frameDeriv y U V
  derivP : frameDeriv y (exponent P ψ) Q
  derivQ : frameDeriv y Q R
  support : inside a b S A
  support₁ : inside a b S U
  support₂ : inside a b S V
  bounds : ∀ w ∈ [[a,b]], LocalData S p K B C D (P w) (y w) (A w) (U w) (V w) (Q w) (R w)

def centeredFamily (L : ℝ) (P : RealFamily) (A : Family)
    (y : ℝ → Plane) (ψ : ℝ → ℝ) (w : ℝ) :=
  centered L (y w) (ψ w) (P w) (A w)

theorem Frame.amplitude {P : RealFamily} {A U V Q R : Family} {y : ℝ → Plane} {ψ : ℝ → ℝ}
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hK : 0 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : IsCompact S) (h : Frame a b S p K B C D P A y ψ U V Q R) :
    amplitude a b (movingCost K B C D) p (centeredFamily L P A y ψ) := by
  have hr := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (root_scale hp hL).1)
  refine amplitude_of_parametric (movingWave.joint h.phase h.value h.center L)
    (h.support.bound h.amp h.center hr hs)
    (h.support₁.bound h.amp₁ h.center hr hs)
    (h.support₂.bound h.amp₂ h.center hr hs)
    (movingCoeff.joint h.phase₁ h.center L) (movingCoeff.joint h.phase₂ h.center L)
    (movingWave.deriv h.derivP L) (h.derivA.moved _) (h.derivU.moved _)
    (movingCoeff.deriv h.derivQ L) ?_ ?_ ?_
  · constructor <;> funext z <;>
      simp [moved,scaledAmp,h.support.endpoints.1,h.support₁.endpoints.1]
  · constructor <;> funext z <;>
      simp [moved,scaledAmp,h.support.endpoints.2,h.support₁.endpoints.2]
  · intro w hw
    exact differentiated_bounds hp hL hK hB hC hD hs
      (fun z hz => (h.support w z hz).2)
      (fun z hz => (h.support₁ w z hz).2)
      (fun z hz => (h.support₂ w z hz).2)
      (h.bounds w hw) (ψ w)

#print axioms Frame.amplitude
end Flandrin.OpposingTemporal.Stationary
