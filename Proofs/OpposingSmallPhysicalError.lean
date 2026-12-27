module
public import OpposingSmallPairing
public import OpposingSmallError

@[expose] public section

/-! The physical small-output estimate in §6.9. Integrating the whole
positive low shell saves q² in the measure. This cancels the q⁻² in
the amplitude even if the detuning approaches zero. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexInnerProductSpace

variable {ε M q γ₀ s a R C δ μ A J : ℝ} {m : ℝ × ℝ → ℂ} {j : ℕ} {χ : ℝ → ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ Four}

theorem LowMask.decomposition (hm : LowMask (paperB ε) q γ₀ m)
    (hε : 0 < ε) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hg : γ₀ ≤ 1)
    (hχ : Continuous χ) (hs : 0 < s) (hR : 0 < R) (hC : 0 ≤ C)
    (hc : ∀ p, ‖lowWeight ε M j χ m p‖ ≤ C)
    (hJ : ∀ z t : ℝ, z ∈ times → |gamma (paperB ε) (q*z) t| ≤ γ₀ →
      ∀ y : Four, ‖y‖ ≤ 2*R → jet b 3 (cartFamily hs a R (paperB ε) M q z t y) ≤ J) :
    Decomposes (maskMeasure m) b (paperB ε) a R s γ₀ (C * (q^2)⁻¹) J hM hq
      (maskedBlock s a R M q (block 4 ε (one_div_pos.mpr hM) M j χ m)) := by
  let Y := maskedBlock s a R M q (block 4 ε (one_div_pos.mpr hM) M j χ m)
  refine ⟨{0},fun _ => blockCoordinates hM hq Y,?_,?_⟩
  · intro f
    rw [Finset.sum_singleton,blockCoordinates_apply]
    change scaler 4 hM (Y f) =
      scaler 4 hM (Y ((inputScale hM hq).symm (inputScale hM hq f)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  intro k hk
  obtain rfl : k = 0 := Finset.mem_singleton.mp hk
  have hz (u : Function.support m) : u.val.1/q ∈ times :=
    (hm.band u.val u.property).1
  have hγ (u : Function.support m) : |gamma (paperB ε) (q*(u.val.1/q)) u.val.2| ≤ γ₀ := by
    rw [mul_div_cancel₀ _ hq.ne']
    exact (hm.band u.val u.property).2.2
  refine ⟨_,_,_,fun u => cartFamily hs a R (paperB ε) M q (u.val.1/q) u.val.2,
    hm.damped_block hε hM hq hq' hg hχ j s a hR,fun _ _ _ _ => rfl,
    hz,fun u => (hm.band u.val u.property).2.1,hγ,hm.weightFactor_bound hM hq hC hc,?_⟩
  exact fun u => hJ _ _ (hz u) (hγ u)

theorem physical_shell_error (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ q : ℝ, 0 < q → q ≤ δ → ∀ n : ℕ, (2:ℝ)^n ≤ M*q →
      ∀ m : ℝ × ℝ → ℂ, LowMask (paperB ε) q γ₀ m →
      ‖(transform 4 ε (annularPosition a R M q)).comp
        (maskedBlock s a R M q (block 4 ε (one_div_pos.mpr hM) M j χ m))‖ ≤
        D * (1/2:ℝ)^n := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨J,hJ,hjet⟩ := family_jet w hc.out_pos b 3
  obtain ⟨C,hC,hbound⟩ := lowWeight_bound hj hχ hs
  let hr := shellInner_pos ε w.inner
  let R₁ := 2*R
  have hA := zero_le_one.trans w.initial.one
  have hk := cost_nonneg b hA 3 (low Four hr)
  have hw := windowNorm_nonneg (V := Four) R₁
  have hb := paperB_pos ε
  let B := C * cost b A 3 (low Four hr) * J * windowNorm Four R₁
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * (B * (180*paperB ε)),by positivity,?_⟩
  intro M hM hM₁ q hq hq' n hL m hm
  have hq₁ := hq'.trans w.initial.band.small
  have hg₁ := hg.trans w.initial.band.small
  have hL₁ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have : IsFiniteMeasure (maskMeasure m) := hm.finite hb hq hq₁ hg₁
  have hd := hm.decomposition (b := b) (a := a) (J := J) hε hM hq hq₁ hg₁ hχ
    hc.out_pos w.outer hC (hbound M hM₁ m hm.bound)
    (fun z t hz hγ => hjet M q z t hM hq hL₁ hq' hz (hγ.trans hg))
  have he := (hd.model w hc hg hq' hL).bound hr hA (by positivity) hJ
  refine he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have hv := hm.area hb hq hq₁ hg₁
  calc
    _ = B * ((q^2)⁻¹ * (maskMeasure m).real univ) := by unfold errorCost B R₁; ring
    _ ≤ B * ((q^2)⁻¹ * ((180*paperB ε)*q^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by positivity)) hB
    _ = _ := by rw [mul_comm (180*paperB ε),inv_mul_cancel_left₀ (by positivity)]

#print axioms LowMask.decomposition
#print axioms physical_shell_error
end Flandrin.OpposingCutoff.Small
