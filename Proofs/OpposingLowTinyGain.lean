module
public import OpposingLowTinyPair

@[expose] public section

/-! At V ≤ 1/(M²q) the cost per time shell is O((Mq)⁻¹).
The estimate is uniform in the actual relative and central cutoffs. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (scaler LowMask maskMeasure lowWeight lowWeight_bound)
open scoped Real InnerProductSpace
variable {M q T e d : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

def tinyEnergy (M q : ℝ) := 1/(M^2*q)

theorem tiny_low_gain (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) (s : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M q d : ℝ, 1 ≤ M → 0 < q → q ≤ 1 → d ≤ 1 →
      ∀ (m : ℝ × ℝ → ℂ), LowMask (paperB e) q d m → ∀ (ℓ : ℕ) (v f : Data ℝ),
      (∀ᵐ V ∂volume, tinyEnergy M q < V → f V = 0) →
      ‖retainedLowPair e M q s T 1 j χ m ℓ v f‖ ≤ C * (M*q)⁻¹ * (‖v‖*‖f‖) := by
  obtain ⟨B,hB,hb⟩ := lowWeight_bound hj hχ hs
  have hp : 0 < paperB e := paperB_pos e
  refine ⟨B * (180*paperB e) * Real.pi^2 * (2*T)^2,by positivity,?_⟩
  intro M q d hM hq hq' hd m hm ℓ v f hf
  have hr := zero_lt_one.trans_le hM
  have ht : 0 ≤ tinyEnergy M q := by unfold tinyEnergy; positivity
  have := hm.finite hp hq hq' hd
  let Y := ((q^2)⁻¹ * Real.pi^2 * (tinyEnergy M q * ‖f‖)) * ((2*T)^2*M * ‖v‖)
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine (norm_integral_le_of_norm_le_const (C:=B*Y) (ae_of_all _ ?_)).trans ?_
  · intro p
    rw [norm_mul]
    exact mul_le_mul (hb M hM m hm.bound p) (tiny_scalar_pair (shearB_one_le e) hr hT hq
      (hm.band _ p.property).1 ht s _ ℓ v f hf) (norm_nonneg _) hB
  · have ha := hm.area hp hq hq' hd
    refine (mul_le_mul_of_nonneg_left ha (mul_nonneg hB hy)).trans_eq ?_
    unfold Y tinyEnergy
    field_simp

theorem retained_low_add (hm : LowMask (paperB e) q d m)
    (he : 0 < e) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hd : d ≤ 1)
    (hχ : Continuous χ) (s T : ℝ) (j ℓ : ℕ) (v f g : Data ℝ) :
    retainedLowPair e M q s T 1 j χ m ℓ v (f+g : Data ℝ) =
      retainedLowPair e M q s T 1 j χ m ℓ v f + retainedLowPair e M q s T 1 j χ m ℓ v g := by
  let a := angularZonalColumn ℓ tubePole
  have hs : angularZonalProj ℓ a = a := angularZonalColumn_fixed _ _
  have h : ⟪a,angularZonalProj ℓ a⟫_ℂ ≠ 0 := by
    rw [hs]
    exact inner_self_ne_zero.mpr (angularZonalColumn_nonzero _ _)
  have ht : retainedPhysicalTensor (angularZonalProj ℓ a) (f+g) =
      retainedPhysicalTensor (angularZonalProj ℓ a) f +
      retainedPhysicalTensor (angularZonalProj ℓ a) g := by
    apply (scaler 4 one_pos).injective
    rw [map_add,retained_tensor_scaler,retained_tensor_scaler,retained_tensor_scaler,map_add]
  apply mul_right_cancel₀ h
  have hw := retained_low_pair hm he hM hq hq' hd one_pos hχ s T j ℓ a a v
  rw [add_mul,← hw,← hw,← hw,ht,map_add,inner_add_right]

end Wigner.Opposing.Tube
