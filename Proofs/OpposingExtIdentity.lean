module
public import OpposingExtError
public import OpposingExtBlock

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

theorem exterior_pairing {e M : ℝ} {χ : ℝ → ℝ} {m : ℤ → ℝ × ℝ → ℂ} {i : ℤ}
    (he : 0 < e) (hM : 0 < M) (hq' : dyadic i ≤ 1)
    (hm : LowMask (paperB e) (dyadic i) 1 (m i)) (hχ : Continuous χ) (j : ℕ)
    {W : ℝ × ℝ → ℝ} (hw : Integrable W volume)
    (hW : ∀ᵐ p ∂volume, ∀ X Y,
      ‖exteriorKernel e M (dyadic i) j χ (m i) X Y p‖ ≤ W p * wideDecay X * wideDecay Y)
    (s a R T : ℝ) (f g : PhysicalH 4) :
    ⟪g,exteriorBlocks e hM j χ m s a R T i f⟫ =
      ((M*dyadic i:ℝ):ℂ)^2 * ∫ z,
        exteriorDifference (exteriorKernel e M (dyadic i) j χ (m i)) s a R T
          (inputScale hM (dyadic_pos i) f) (scaler 4 hM g) z ∂volume.prod volume := by
  let q := dyadic i
  have hq := dyadic_pos i
  have h (P Q : EnergyMask) :=
    exterior_fubini (exteriorKernel e M q j χ (m i))
      (exterior_kernel_measurable he hM q j hχ hm.measurable) hw hW P Q
      (inputScale hM hq f) (scaler 4 hM g)
  have h' (P Q : EnergyMask) :=
    exterior_block_pair he hM hq hq' hm hχ j P Q f g
  have h₀ := h' exteriorOne exteriorOne
  rw [exterior_one_apply,exterior_one_apply] at h₀
  have h₁ := h' (diskMask (s/2)) (annularMask a R)
  have h₂ := h' (annularMask s T) (diskMask T)
  obtain ⟨hi₀,he₀⟩ := h exteriorOne exteriorOne
  obtain ⟨hi₁,he₁⟩ := h (diskMask (s/2)) (annularMask a R)
  obtain ⟨hi₂,he₂⟩ := h (annularMask s T) (diskMask T)
  have sub_apply (U V : PhysOp 4) (x : PhysicalH 4) : (U-V) x = U x - V x := rfl
  simp only [exteriorBlocks,lowRemainder,remainder,smallOutput,retainedBlocks,
    retainedBlock,lowBlocks,Function.comp_apply,diskPosition,inputWindow,
    sub_apply,ContinuousLinearMap.comp_apply,inner_sub_right]
  unfold exteriorDifference
  rw [h₀,h₁,h₂,he₀,he₁,he₂,integral_sub (hi₀.sub' hi₁) hi₂,
    integral_sub hi₀ hi₁,mul_sub,mul_sub]

#print axioms exterior_pairing
end Flandrin.OpposingShell
