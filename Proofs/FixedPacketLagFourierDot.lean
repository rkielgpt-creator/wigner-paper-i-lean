module
public import FixedPacketTensorDot
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex VectorFourier
open scoped FourierTransform ContDiff Topology BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def decayWeight (r : ℕ) (x : V) : ℝ := (1+‖x‖) ^ (-(r:ℝ))

section
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem decayWeight_nonneg (r : ℕ) (x : V) : 0 ≤ decayWeight r x := by
  unfold decayWeight
  positivity

theorem decayWeight_inv (r : ℕ) (x : V) :
    decayWeight r x = ((1+‖x‖)^r)⁻¹ := by
  rw [decayWeight, Real.rpow_neg (by positivity), Real.rpow_natCast]

end

theorem decayWeight_integrable (r : ℕ) (hr : Module.finrank ℝ V < r) :
    Integrable (decayWeight (V:=V) r) :=
  integrable_one_add_norm (μ:=volume) (by exact_mod_cast hr)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lagDeriv_bound (H : 𝓢(V×V,ℂ)) (q y : V) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun t => H (q,t)) y‖ ≤ ‖iteratedFDeriv ℝ j H (q,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ V V
  let A : V×V → ℂ := fun z => H ((q,0)+z)
  have hA : ContDiff ℝ ∞ A := H.smooth'.comp (contDiff_const.add contDiff_id)
  have hl (z) : L z = (0,z) := rfl
  have he : (fun t => H (q,t)) = A ∘ L := by funext z; simp [A,hl]
  rw [he]
  rw [L.iteratedFDeriv_comp_right hA y (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [A, iteratedFDeriv_comp_add_left, hl, Prod.mk_add_mk,
    add_zero, zero_add, Finset.prod_const, Finset.card_fin]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j H (q,y)‖ * (1:ℝ)^j := by
      gcongr
      exact ContinuousLinearMap.norm_inr_le_one ℝ V V
    _ = _ := by simp

/-- Restrict to the actual lag variable at a fixed midpoint. -/
def lagSlice (H : 𝓢(V×V,ℂ)) (q : V) : 𝓢(V,ℂ) where
  toFun y := H (q,y)
  smooth' := H.smooth'.comp (contDiff_const.prodMk contDiff_id)
  decay' k n := ⟨SchwartzMap.seminorm ℂ k n H, fun y =>
    calc
      _ ≤ ‖(q,y)‖^k * ‖iteratedFDeriv ℝ n H (q,y)‖ := by
        gcongr
        · exact norm_snd_le (q,y)
        · exact lagDeriv_bound H q y n
      _ ≤ _ := H.le_seminorm ℂ k n (q,y)⟩

section
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem lagSlice_apply (H : 𝓢(V×V,ℂ)) (q y : V) : lagSlice H q y = H (q,y) := rfl

/-- The midpoint and lag weights are controlled together by the true
Schwartz seminorms on both variables. -/
theorem lag_weight_bound (H : 𝓢(V×V,ℂ)) (q y : V) (r n j : ℕ) (hj : j ≤ n) :
    (1+‖q‖)^r * ‖iteratedFDeriv ℝ j (lagSlice H q) y‖ ≤
      tensorCost H (2*r) n * decayWeight r y := by
  have h := tensorCost_bound H (2*r) n j hj (q,y)
  rw [decayWeight_inv]
  apply (le_mul_inv_iff₀ (by positivity : 0<(1+‖y‖)^r)).2
  calc
    _ ≤ (1+‖(q,y)‖)^(2*r) * ‖iteratedFDeriv ℝ j H (q,y)‖ := by
      rw [two_mul, pow_add]
      have hd := lagDeriv_bound H q y j
      change (1+‖q‖)^r * ‖iteratedFDeriv ℝ j (fun t=>H (q,t)) y‖ *
        (1+‖y‖)^r ≤ _
      calc
        _ = ((1+‖q‖)^r * (1+‖y‖)^r) * ‖iteratedFDeriv ℝ j (fun t=>H (q,t)) y‖ := by ring
        _ ≤ _ := by
          gcongr
          · exact norm_fst_le (q,y)
          · exact norm_snd_le (q,y)
    _ ≤ _ := h

end

theorem lag_integral_bound (H : 𝓢(V×V,ℂ)) (q : V)
    (r n j : ℕ) (hr : Module.finrank ℝ V < r) (hj : j ≤ n) :
    (1+‖q‖)^r * (∫ y, ‖iteratedFDeriv ℝ j (lagSlice H q) y‖) ≤
      tensorCost H (2*r) n * (∫ y : V, decayWeight r y) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono
  · have h := (lagSlice H q).integrable_pow_mul_iteratedFDeriv volume 0 j
    simpa using h.const_mul ((1+‖q‖)^r)
  · exact (decayWeight_integrable r hr).const_mul _
  · exact fun y => lag_weight_bound H q y r n j hj

def lagFourier (H : 𝓢(V×V,ℂ)) (q p : V) : ℂ :=
  (𝓕 (lagSlice H q)) p

theorem lagFourier_integral (H : 𝓢(V×V,ℂ)) (q p : V) :
    lagFourier H q p = ∫ y, phase y p * H (q,y) := by
  simp [lagFourier, SchwartzMap.fourier_coe, Real.fourier_eq, phase, Circle.smul_def,
    lagSlice_apply, smul_eq_mul]

theorem lagFourier_measurable (H : 𝓢(V×V,ℂ)) :
    StronglyMeasurable (fun x : V×V => lagFourier H x.1 x.2) := by
  simp_rw [lagFourier_integral]
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry
  simp_rw [phase, Real.fourierChar_apply]
  exact (by fun_prop : Continuous (fun x : (V×V)×V =>
    Complex.exp (↑(2*Real.pi* -inner ℝ x.2 x.1.2)*Complex.I) * H (x.1.1,x.2))).stronglyMeasurable

def lagCost (H : 𝓢(V×V,ℂ)) (r : ℕ) : ℝ :=
  tensorCost H (2*r) r * (∫ y : V, decayWeight r y)

theorem lagCost_nonneg (H : 𝓢(V×V,ℂ)) (r : ℕ) : 0 ≤ lagCost H r := by
  exact mul_nonneg (tensorCost_nonneg H _ _) (integral_nonneg (decayWeight_nonneg r))

theorem lagFourier_zero_weight (H : 𝓢(V×V,ℂ)) (q p : V)
    (r : ℕ) (hr : Module.finrank ℝ V < r) :
    (1+‖q‖)^r * ‖lagFourier H q p‖ ≤ lagCost H r := by
  have h1 := Real.norm_fourier_le_integral_norm (⇑(lagSlice H q)) p
  have h2 := lag_integral_bound H q r r 0 hr (Nat.zero_le _)
  unfold lagCost
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  simpa [lagFourier, SchwartzMap.fourier_coe] using h2

theorem lagFourier_high_weight (H : 𝓢(V×V,ℂ)) (q p : V)
    (r : ℕ) (hr : Module.finrank ℝ V < r) :
    (1+‖q‖)^r * (‖p‖^r * ‖lagFourier H q p‖) ≤
      2^r * (r+1:ℝ) * lagCost H r := by
  let f := lagSlice H q
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K:=0) (N:=⊤) (f:=⇑f) (f.smooth' : ContDiff ℝ ∞ (⇑f))
    (fun k n _ _ => f.integrable_pow_mul_iteratedFDeriv volume k n)
    (k:=0) (n:=r) (by simp) (by simp) p
  simp only [pow_zero, one_mul, zero_add,
    Finset.range_one, Finset.sum_product, Finset.sum_singleton, Nat.cast_zero] at h
  calc
    _ ≤ (1+‖q‖)^r * (2^r * ∑ j ∈ Finset.range (r+1), ∫ y, ‖iteratedFDeriv ℝ j (lagSlice H q) y‖) :=
      mul_le_mul_of_nonneg_left (by simpa [f,lagFourier,SchwartzMap.fourier_coe] using h) (by positivity)
    _ = 2^r * ∑ j ∈ Finset.range (r+1), (1+‖q‖)^r *
        (∫ y, ‖iteratedFDeriv ℝ j (lagSlice H q) y‖) := by rw [← Finset.mul_sum]; ring
    _ ≤ 2^r * ∑ j ∈ Finset.range (r+1), lagCost H r := by
      gcongr with j hj
      exact lag_integral_bound H q r r j hr (Finset.mem_range_succ_iff.mp hj)
    _ = _ := by simp; ring

def FourierCost (H : 𝓢(V×V,ℂ)) (r : ℕ) : ℝ :=
  2^r * (lagCost H r + 2^r * (r+1:ℝ) * lagCost H r)

theorem FourierCost_nonneg (H : 𝓢(V×V,ℂ)) (r : ℕ) : 0 ≤ FourierCost H r := by
  unfold FourierCost
  positivity [lagCost_nonneg H r]

theorem lagFourier_decay (H : 𝓢(V×V,ℂ)) (q p : V)
    (r : ℕ) (hr : Module.finrank ℝ V < r) :
    ‖lagFourier H q p‖ ≤ FourierCost H r * decayWeight r q * decayWeight r p := by
  have h1 := lagFourier_zero_weight H q p r hr
  have h2 := lagFourier_high_weight H q p r hr
  have hb := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=r)
    (x:=‖p‖) (f:=(1+‖q‖)^r * ‖lagFourier H q p‖) (norm_nonneg _)
    (by positivity) h1 (by simpa [mul_assoc,mul_comm,mul_left_comm] using h2)
  simp only [pow_zero,one_mul] at hb
  rw [decayWeight_inv r q,mul_right_comm]
  apply (le_mul_inv_iff₀ (by positivity : 0<(1+‖q‖)^r)).2
  simpa [FourierCost,decayWeight,mul_assoc,mul_comm,mul_left_comm] using hb

/-- No Schwartz-valued integration is required; this is an ordinary
integrable function on the physical phase-space product. -/
theorem lagFourier_scaled_integrable (H : 𝓢(V×V,ℂ)) (r : ℕ)
    (hr : Module.finrank ℝ V < r) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x : V×V => lagFourier H x.1 (c • x.2)) (volume.prod volume) := by
  have h1 := decayWeight_integrable (V:=V) r hr
  have h2 := (integrable_comp_smul_iff volume (decayWeight (V:=V) r) hc).2 h1
  have hD := (h1.mul_prod h2).const_mul (FourierCost H r)
  have hm : Measurable (fun x : V×V => (x.1, c • x.2)) := by fun_prop
  apply hD.mono' ((lagFourier_measurable H).comp_measurable hm).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa [mul_assoc,Function.comp_def] using lagFourier_decay H x.1 (c • x.2) r hr

theorem lagFourier_scaled_L1 (H : 𝓢(V×V,ℂ)) (r : ℕ)
    (hr : Module.finrank ℝ V < r) {c : ℝ} (hc : c ≠ 0) :
    (∫ x : V×V, ‖lagFourier H x.1 (c • x.2)‖ ∂volume.prod volume) ≤
      FourierCost H r * (∫ q : V, decayWeight r q) *
        (∫ p : V, decayWeight r (c • p)) := by
  have h1 := decayWeight_integrable (V:=V) r hr
  have h2 := (integrable_comp_smul_iff volume (decayWeight (V:=V) r) hc).2 h1
  calc
    _ ≤ ∫ x : V×V, FourierCost H r * (decayWeight r x.1 * decayWeight r (c • x.2))
      ∂volume.prod volume := by
      apply integral_mono (lagFourier_scaled_integrable H r hr hc).norm
        ((h1.mul_prod h2).const_mul _)
      intro x
      simpa [mul_assoc,Function.comp_def] using lagFourier_decay H x.1 (c • x.2) r hr
    _ = _ := by rw [integral_const_mul, integral_prod_mul (decayWeight r) (fun z : V => decayWeight r (c • z))]; ring

end WignerPaperIFixedPacket
end
