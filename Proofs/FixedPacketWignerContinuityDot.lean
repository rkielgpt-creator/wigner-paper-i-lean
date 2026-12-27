module
public import FixedPacketLagFourierDot
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex
open scoped FourierTransform ContDiff Topology BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem lagFourier_add (H J : 𝓢(V×V,ℂ)) (q p : V) :
    lagFourier (H+J) q p = lagFourier H q p + lagFourier J q p := by
  unfold lagFourier
  have hs : lagSlice (H+J) q = lagSlice H q + lagSlice J q := by ext y; simp [lagSlice_apply]
  rw [hs, FourierTransform.fourier_add, add_apply]

theorem lagFourier_smul (b : ℂ) (H : 𝓢(V×V,ℂ)) (q p : V) :
    lagFourier (b•H) q p = b • lagFourier H q p := by
  unfold lagFourier
  have hs : lagSlice (b•H) q = b • lagSlice H q := by ext y; simp [lagSlice_apply]
  rw [hs, FourierTransform.fourier_smul, smul_apply]

def symbolFunctional (a : V×V→ℂ) (c : ℝ) (H : 𝓢(V×V,ℂ)) : ℂ :=
  ∫ x : V×V, a x * lagFourier H x.1 (c • x.2) ∂volume.prod volume

theorem symbol_integrable (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (H : 𝓢(V×V,ℂ)) (r : ℕ)
    (hr : Module.finrank ℝ V < r) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x : V×V => a x * lagFourier H x.1 (c • x.2)) (volume.prod volume) :=
  (lagFourier_scaled_integrable H r hr hc).bdd_mul ha.aestronglyMeasurable
    (Eventually.of_forall hB)

theorem symbolFunctional_norm (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (H : 𝓢(V×V,ℂ)) (r : ℕ)
    (hr : Module.finrank ℝ V < r) {c : ℝ} (hc : c ≠ 0) :
    ‖symbolFunctional a c H‖ ≤
      B * (FourierCost H r * (∫ q : V, decayWeight r q) *
        (∫ p : V, decayWeight r (c • p))) := by
  have hB0 : 0 ≤ B := (norm_nonneg (a (0,0))).trans (hB _)
  unfold symbolFunctional
  calc
    _ ≤ ∫ x : V×V, ‖a x * lagFourier H x.1 (c • x.2)‖ ∂volume.prod volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : V×V, B * ‖lagFourier H x.1 (c • x.2)‖ ∂volume.prod volume := by
      apply integral_mono (symbol_integrable a ha B hB H r hr hc).norm
        ((lagFourier_scaled_integrable H r hr hc).norm.const_mul B)
      intro x
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (lagFourier_scaled_L1 H r hr hc) hB0

def symbolLinear (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (c : ℝ) (hc : c ≠ 0) :
    𝓢(V×V,ℂ) →ₗ[ℂ] ℂ where
  toFun := symbolFunctional a c
  map_add' H J := by
    let r := Module.finrank ℝ V + 1
    have hr : Module.finrank ℝ V < r := Nat.lt_succ_self _
    unfold symbolFunctional
    simp_rw [lagFourier_add, mul_add]
    exact integral_add (symbol_integrable a ha B hB H r hr hc)
      (symbol_integrable a ha B hB J r hr hc)
  map_smul' b H := by
    unfold symbolFunctional
    simp_rw [lagFourier_smul, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring

theorem symbolLinear_continuous (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (c : ℝ) (hc : c ≠ 0) :
    Continuous (symbolLinear a ha B hB c hc) := by
  let r := Module.finrank ℝ V + 1
  have hr : Module.finrank ℝ V < r := Nat.lt_succ_self _
  let J := ∫ q : V, decayWeight r q
  let K := ∫ p : V, decayWeight r (c • p)
  let C : ℝ := B * 2^r * (1+2^r*(r+1:ℝ)) * 2^(2*r) * J * J * K
  have hB0 : 0 ≤ B := (norm_nonneg (a (0,0))).trans (hB _)
  have hJ : 0 ≤ J := integral_nonneg (decayWeight_nonneg r)
  have hK : 0 ≤ K := integral_nonneg (fun x => decayWeight_nonneg r (c • x))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply (schwartz_withSeminorms ℂ (V×V) ℂ).continuous_normedSpace_rng ℂ
    (symbolLinear a ha B hB c hc)
  refine ⟨Finset.Iic (2*r,r), ⟨C,hC⟩, ?_⟩
  intro H
  change ‖symbolFunctional a c H‖ ≤ C * (Finset.Iic (2*r,r)).sup
    (fun ij => SchwartzMap.seminorm ℂ ij.1 ij.2) H
  apply (symbolFunctional_norm a ha B hB H r hr hc).trans_eq
  simp only [FourierCost, lagCost, tensorCost, C,J,K]
  ring

def symbolCLM (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) (c : ℝ) (hc : c ≠ 0) :
    𝓢(V×V,ℂ) →L[ℂ] ℂ :=
  ⟨symbolLinear a ha B hB c hc, symbolLinear_continuous a ha B hB c hc⟩

/-- Actual midpoint and lag change (q,y) ↦ (q+y/2,q−y/2). -/
def lagEquiv : (V×V) ≃L[ℝ] (V×V) :=
  ({ toFun := fun z => (z.1+(1/2:ℝ)•z.2,z.1-(1/2:ℝ)•z.2)
     invFun := fun z => ((1/2:ℝ)•(z.1+z.2),z.1-z.2)
     left_inv := by intro z; apply Prod.ext <;> dsimp <;> module
     right_inv := by intro z; apply Prod.ext <;> dsimp <;> module
     map_add' := by intro x y; apply Prod.ext <;> dsimp <;> module
     map_smul' := by intro a x; apply Prod.ext <;> dsimp <;> module } :
      (V×V) ≃ₗ[ℝ] (V×V)).toContinuousLinearEquiv

def conjugateSchwartz (g : 𝓢(V,ℂ)) : 𝓢(V,ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap g

section
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem conjugateSchwartz_apply (g : 𝓢(V,ℂ)) (x : V) :
    conjugateSchwartz g x = conj (g x) := rfl

theorem conjugateSchwartz_continuous : Continuous (conjugateSchwartz (V:=V)) :=
  (SchwartzMap.postcompCLM (E:=V) (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap).continuous

end

def correlationSchwartz (f g : 𝓢(V,ℂ)) : 𝓢(V×V,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ lagEquiv (tensorSchwartz f (conjugateSchwartz g))

section
omit [MeasurableSpace V] [BorelSpace V]

theorem correlationSchwartz_apply (f g : 𝓢(V,ℂ)) (q y : V) :
    correlationSchwartz f g (q,y) = f (q+(1/2:ℝ)•y) * conj (g (q-(1/2:ℝ)•y)) := rfl

theorem correlationSchwartz_continuous :
    Continuous (fun fg : 𝓢(V,ℂ)×𝓢(V,ℂ) => correlationSchwartz fg.1 fg.2) :=
  by
  have hc : Continuous (fun p : 𝓢(V,ℂ) × 𝓢(V,ℂ) => (p.1,conjugateSchwartz p.2)) :=
    continuous_fst.prodMk (conjugateSchwartz_continuous.comp continuous_snd)
  have ht : Continuous (fun p : 𝓢(V,ℂ) × 𝓢(V,ℂ) => tensorSchwartz p.1 (conjugateSchwartz p.2)) :=
    (tensorSchwartz_continuous (E := V) (F := V)).comp hc
  exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lagEquiv (V := V))).continuous.comp ht

end

def physicalScale : ℝ := (2*Real.pi)⁻¹

theorem physicalScale_ne_zero : physicalScale ≠ 0 := by unfold physicalScale; positivity

def physicalWigner (f g : 𝓢(V,ℂ)) (q p : V) : ℂ :=
  ((2*(Real.pi:ℂ))⁻¹)^(Module.finrank ℝ V) *
    lagFourier (correlationSchwartz f g) q (physicalScale • p)

theorem physicalWigner_integral (f g : 𝓢(V,ℂ)) (q p : V) :
    physicalWigner f g q p =
    ((2*(Real.pi:ℂ))⁻¹)^(Module.finrank ℝ V) *
      ∫ y, Complex.exp (-(Complex.I)*(inner ℝ y p:ℂ)) *
        f (q+(1/2:ℝ)•y) * conj (g (q-(1/2:ℝ)•y)) := by
  unfold physicalWigner
  rw [lagFourier_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [correlationSchwartz_apply, phase, Real.fourierChar_apply]
  have h : (2*Real.pi * -inner ℝ y (physicalScale • p):ℝ) = -inner ℝ y p := by
    rw [real_inner_smul_right]
    unfold physicalScale
    field_simp [Real.pi_ne_zero]
  rw [h,Complex.ofReal_neg,neg_mul,mul_comm _ Complex.I,← neg_mul,← mul_assoc]

def physicalPairing (a : V×V→ℂ) (f g : 𝓢(V,ℂ)) : ℂ :=
  ∫ x : V×V, a x * physicalWigner f g x.1 x.2 ∂volume.prod volume

theorem physicalPairing_eq (a : V×V→ℂ) (f g : 𝓢(V,ℂ)) :
    physicalPairing a f g =
      ((2*(Real.pi:ℂ))⁻¹)^(Module.finrank ℝ V) *
        symbolFunctional a physicalScale (correlationSchwartz f g) := by
  unfold physicalPairing physicalWigner symbolFunctional
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- A bounded measurable symbol induces a continuous pairing in the full
Schwartz topology, even on unbounded phase space. No L² operator
boundedness is an input. -/
theorem physicalPairing_continuous (a : V×V→ℂ) (ha : Measurable a) (B : ℝ)
    (hB : ∀ x, ‖a x‖ ≤ B) :
    Continuous (fun fg : 𝓢(V,ℂ)×𝓢(V,ℂ) => physicalPairing a fg.1 fg.2) := by
  simp_rw [physicalPairing_eq]
  exact continuous_const.mul
    ((symbolCLM a ha B hB physicalScale physicalScale_ne_zero).continuous.comp
      correlationSchwartz_continuous)

end WignerPaperIFixedPacket
end
