module
public import OpposingLowFieldGroups

@[expose] public section

/-! Reindexing preserves both the common physical Fourier cutoff and the angular sum. -/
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

def fieldBlock (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator Four) (Q : ℤ → Symbol Four)
    (P : Finset ι) (G : ι → TubeAngularL2) (v : ι → Data ℝ) (R : ℝ) (n : ι → ℕ) (p : Triple) :=
  synthesisOp B Q p.1 (liftedField P G (fun l => A (dyadicParams R p) (n l+1) (v l)))

theorem project_field (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator Four) (Q : ℤ → Symbol Four)
    (P : Finset ι) (G : ι → TubeAngularL2) (v : ι → Data ℝ) (R : ℝ) (n : ι → ℕ)
    (I : Finset Triple) (g : ℤ → Triple) (hg : ∀ p ∈ I, g p.1 = p) :
    ∑ p ∈ I, fieldBlock A B Q P G v R n p =
      fieldGroup A B Q P G v n (dyadicParams R ∘ g) (I.image Prod.fst) := by
  have hi : InjOn Prod.fst (I : Set Triple) := fun p hp q hq he =>
    (hg p hp).symm.trans ((congrArg g he).trans (hg q hq))
  rw [fieldGroup,Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [fieldBlock,Function.comp_apply,hg p hp]

theorem EnergyBlocks.short_field (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ι → ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧ rhoIndex p = k ∧ etaIndex p = m) :
    ‖∑ p ∈ I, fieldBlock A B Q P G v R n p‖ ≤
      D*(C*dyadic k*(8*√(dyadic m)))*overlapFactor w*‖liftedField P G v‖ := by
  let g (i : ℤ) : Triple := (i,i+m,i+m+k)
  have hg (p : Triple) (hp : p ∈ I) : g p.1 = p := by
    obtain ⟨_,hk,hm⟩ := hf p hp
    simp only [g,Prod.ext_iff,rhoIndex,etaIndex] at *
    exact ⟨True.intro,by omega,by omega⟩
  rw [project_field A B Q P G v R n I g hg]
  apply h.ratio_field hQ hB hoG hpv hw hR (dyadic_pos k) (dyadic_pos m)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hs,hk,hm⟩ := hf p hp
  simp only [Function.comp_apply,hg p hp]
  exact ⟨hs,rfl,rfl,dyadic_ratio_eta R hm,dyadic_ratio_rho R hk⟩

theorem EnergyBlocks.long_field (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ι → ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧
      rhoIndex p = k ∧ ¬ etaIndex p ≤ 5 ∧ detuneIndex p = m) :
    ‖∑ p ∈ I, fieldBlock A B Q P G v R n p‖ ≤
      D*(C*dyadic k*detuneWeight (R*dyadic m))*overlapFactor w*‖liftedField P G v‖ := by
  let g (i : ℤ) : Triple := (i,(m-i)/2,(m-i)/2+k)
  have hg (p : Triple) (hp : p ∈ I) : g p.1 = p := by
    obtain ⟨_,hk,_,hm⟩ := hf p hp
    simp only [g,Prod.ext_iff,rhoIndex,detuneIndex] at *
    exact ⟨True.intro,by omega,by omega⟩
  rw [project_field A B Q P G v R n I g hg]
  apply h.detuning_field hQ hB hoG hpv hw (dyadic_pos k) (mul_pos hR (dyadic_pos m))
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hs,hk,ht,hm⟩ := hf p hp
  simp only [Function.comp_apply,hg p hp]
  exact ⟨hs,rfl,dyadic_large R ht,dyadic_detuning R hm,dyadic_ratio_rho R hk⟩

end Flandrin.OpposingTemporal.Stationary.Low
