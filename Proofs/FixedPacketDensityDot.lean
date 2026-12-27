module
public import FixedPacketErrorDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex VectorFourier
open scoped FourierTransform ContDiff Topology RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def phaseJetConstant (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) : ℝ := (2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖)^k

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phaseJetConstant_nonneg (k : ℕ) : 0 ≤ phaseJetConstant V k := by
  unfold phaseJetConstant
  positivity

theorem phase_temperate (ξ : V) : (phase ξ).HasTemperateGrowth := by
  refine ⟨phase_smooth ξ, fun k => ⟨0, ‖phaseJet k ξ‖, fun x => ?_⟩⟩
  rw [phase_iteratedFDeriv, norm_smul, phase_norm]
  simp

def trigApprox (f : 𝓢(V,ℂ)) (n : ℕ) (x : V) : ℂ :=
  ∑ a ∈ (quantize (V:=V) n).range, fiberWeight f (quantize n) a • phase a x

theorem trigApprox_smooth (f : 𝓢(V,ℂ)) (n : ℕ) :
    ContDiff ℝ ∞ (trigApprox f n) := by
  unfold trigApprox
  exact ContDiff.sum (fun a _ => (phase_smooth a).const_smul _)

theorem trigApprox_jet (f : 𝓢(V,ℂ)) (n k : ℕ) (x : V) :
    iteratedFDeriv ℝ k (trigApprox f n) x =
      ∫ ξ, f ξ • kernel (phaseJet k) (quantize n ξ) x := by
  classical
  unfold trigApprox
  rw [iteratedFDeriv_fun_sum_apply]
  · rw [integral_fiber f f.integrable (quantize n) (fun a => kernel (phaseJet k) a x)]
    apply Finset.sum_congr rfl
    intro a _
    rw [iteratedFDeriv_const_smul_apply'
      ((phase_smooth a).of_le (by simp)).contDiffAt, phase_iteratedFDeriv]
    rfl
  · intro a _
    exact ((phase_smooth a).const_smul _).contDiffAt.of_le (by simp)

theorem fourier_jet (f : 𝓢(V,ℂ)) (k : ℕ) (x : V) :
    iteratedFDeriv ℝ k (⇑(𝓕 f : 𝓢(V,ℂ))) x = ∫ ξ, f ξ • kernel (phaseJet k) ξ x := by
  rw [SchwartzMap.fourier_coe]
  rw [Real.iteratedFDeriv_fourier (N := (⊤ : ℕ∞))
    (fun j _ => f.integrable_pow_mul volume j) f.continuous.aestronglyMeasurable
    (n:=k) (by simp)]
  rw [Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  ext m
  simp only [kernel, phaseJet, phase, Circle.smul_def, smul_apply,
    fourierPowSMulRight_apply]
  simp [smul_eq_mul, mul_comm, mul_left_comm]

theorem FourierApprox_deriv_bound (f : 𝓢(V,ℂ)) (n k : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ k (fun y => (𝓕 f) y - trigApprox f n y) x‖ ≤
      (1+‖x‖) * errorMass f (phaseJet k) n := by
  change ‖iteratedFDeriv ℝ k (⇑(𝓕 f : 𝓢(V,ℂ)) - trigApprox f n) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((𝓕 f : 𝓢(V,ℂ)).smooth k).contDiffAt
    ((trigApprox_smooth f n).of_le (by simp)).contDiffAt, fourier_jet, trigApprox_jet]
  exact quantized_kernel_bound f (phaseJet k) (phaseJet_cont k)
    (phaseJetConstant V k) (phaseJetConstant_nonneg k) k n (phaseJet_norm k) x

theorem phaseError_tendsto (f : 𝓢(V,ℂ)) (k : ℕ) :
    Tendsto (errorMass f (phaseJet k)) atTop (𝓝 0) :=
  errorMass_tendsto f (phaseJet k) (phaseJet_cont k)
    (phaseJetConstant V k) (phaseJetConstant_nonneg k) k (phaseJet_norm k)

def modulated (g : 𝓢(V,ℂ)) (ξ : V) : 𝓢(V,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (phase ξ) g

theorem modulated_apply (g : 𝓢(V,ℂ)) (ξ x : V) :
    modulated g ξ x = phase ξ x * g x := by
  rw [modulated, SchwartzMap.smulLeftCLM_apply_apply (phase_temperate ξ)]
  rfl

def modulatedApprox (g f : 𝓢(V,ℂ)) (n : ℕ) : 𝓢(V,ℂ) :=
  ∑ a ∈ (quantize (V:=V) n).range, fiberWeight f (quantize n) a • modulated g a

theorem modulatedApprox_apply (g f : 𝓢(V,ℂ)) (n : ℕ) (x : V) :
    modulatedApprox g f n x = g x * trigApprox f n x := by
  simp only [modulatedApprox, trigApprox, sum_apply, smul_apply,
    modulated_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- For compactly supported smooth f and a nowhere zero Schwartz g,
division by g stays smooth and compactly supported. -/
def quotientSchwartz (g f : 𝓢(V,ℂ)) (hg : ∀ x, g x ≠ 0)
    (hf : HasCompactSupport (f : V → ℂ)) : 𝓢(V,ℂ) :=
  let q : V → ℂ := fun x => f x / g x
  have hq : HasCompactSupport q := by
    change HasCompactSupport (fun x => f x * (g x)⁻¹)
    exact hf.mul_right
  hq.toSchwartzMap (f.smooth'.mul (g.smooth'.inv hg))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem quotientSchwartz_apply (g f : 𝓢(V,ℂ)) (hg : ∀ x, g x ≠ 0)
    (hf : HasCompactSupport (f : V → ℂ)) (x : V) :
    quotientSchwartz g f hg hf x = f x / g x := rfl

def semCost (g f : 𝓢(V,ℂ)) (k j n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ k i g + SchwartzMap.seminorm ℂ (k+1) i g) *
    errorMass f (phaseJet (j-i)) n

theorem semCost_nonneg (g f : 𝓢(V,ℂ)) (k j n : ℕ) : 0 ≤ semCost g f k j n := by
  unfold semCost
  exact Finset.sum_nonneg fun i _ => by positivity [errorMass_nonneg f (phaseJet (j-i)) n]

theorem semCost_tendsto (g f : 𝓢(V,ℂ)) (k j : ℕ) :
    Tendsto (semCost g f k j) atTop (𝓝 0) := by
  unfold semCost
  have h : ∀ i, Tendsto (fun n => (j.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ k i g + SchwartzMap.seminorm ℂ (k+1) i g) *
      errorMass f (phaseJet (j-i)) n) atTop (𝓝 0) := by
    intro i
    simpa using tendsto_const_nhds.mul (phaseError_tendsto f (j-i))
  simpa using tendsto_finsetSum (Finset.range (j+1)) (fun i _ => h i)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem productError_bound (g : 𝓢(V,ℂ)) (e : V → ℂ)
    (he : ContDiff ℝ ∞ e) (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (x : V) (hl : ∀ i, ‖iteratedFDeriv ℝ i e x‖ ≤ (1+‖x‖) * E i)
    (k j : ℕ) :
    ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => g y * e y) x‖ ≤
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ k i g + SchwartzMap.seminorm ℂ (k+1) i g) * E (j-i) := by
  have hd := norm_iteratedFDeriv_mul_le (g.smooth' : ContDiff ℝ ∞ (⇑g))
    he x (n:=j) (by simp)
  apply (mul_le_mul_of_nonneg_left hd (pow_nonneg (norm_nonneg x) k)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hg : ‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ * (1+‖x‖) ≤
      SchwartzMap.seminorm ℂ k i g + SchwartzMap.seminorm ℂ (k+1) i g := by
    have h1 := g.le_seminorm ℂ k i x
    have h2 := g.le_seminorm ℂ (k+1) i x
    rw [pow_succ] at h2
    rw [mul_add,mul_one,mul_right_comm _ _ ‖x‖]
    exact add_le_add h1 h2
  calc
    _ ≤ ‖x‖^k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
        ((1+‖x‖) * E (j-i))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hl _) (by positivity)) (by positivity)
    _ = (j.choose i : ℝ) * (‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ * (1+‖x‖)) * E (j-i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (hE _)

private theorem approx_error_apply (g h : 𝓢(V,ℂ)) (n : ℕ) :
    (⇑(SchwartzMap.smulLeftCLM ℂ (⇑(𝓕 h : 𝓢(V,ℂ))) g - modulatedApprox g h n)
      : V → ℂ) = fun y => g y * ((𝓕 h) y - trigApprox h n y) := by
  funext y
  rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (𝓕 h : 𝓢(V,ℂ)).hasTemperateGrowth,
    modulatedApprox_apply, smul_eq_mul]
  ring

/-- Uniform bound in each Schwartz seminorm. -/
theorem modulatedApprox_seminorm (g h : 𝓢(V,ℂ)) (k j n : ℕ) :
    let target := SchwartzMap.smulLeftCLM ℂ (⇑(𝓕 h : 𝓢(V,ℂ))) g
    SchwartzMap.seminorm ℂ k j (target - modulatedApprox g h n) ≤ semCost g h k j n := by
  dsimp only
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (semCost_nonneg g h k j n)
  intro x
  rw [approx_error_apply]
  have hprod : ContDiff ℝ ∞ (fun y => (𝓕 h) y - trigApprox h n y) :=
    (𝓕 h : 𝓢(V,ℂ)).smooth'.sub (trigApprox_smooth h n)
  exact productError_bound g _ hprod (fun i => errorMass h (phaseJet i) n)
    (fun _ => errorMass_nonneg _ _ _) x (fun i => FourierApprox_deriv_bound h n i x) k j

theorem modulatedApprox_tendsto (g h : 𝓢(V,ℂ)) :
    Tendsto (modulatedApprox g h) atTop
      (𝓝 (SchwartzMap.smulLeftCLM ℂ (⇑(𝓕 h : 𝓢(V,ℂ))) g)) := by
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds]
  rintro ⟨k,j⟩ ε hε
  have he := (semCost_tendsto g h k j).eventually (gt_mem_nhds hε)
  filter_upwards [he] with n hn
  rw [SchwartzMap.schwartzSeminormFamily_apply, ← neg_sub (SchwartzMap.smulLeftCLM ℂ (⇑(𝓕 h : 𝓢(V,ℂ))) g) (modulatedApprox g h n), map_neg_eq_map]
  exact (modulatedApprox_seminorm g h k j n).trans_lt hn

theorem modulatedApprox_mem_span (g h : 𝓢(V,ℂ)) (n : ℕ) :
    modulatedApprox g h n ∈ Submodule.span ℂ (range (modulated g)) := by
  classical
  unfold modulatedApprox
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

/-- A general form of the printed packet-density lemma. The approximants
are finite sums, and the closure is in the full Schwartz topology. -/
theorem modulated_dense (g : 𝓢(V,ℂ)) (hg : ∀ x, g x ≠ 0) :
    Dense (↑(Submodule.span ℂ (range (modulated g))) : Set 𝓢(V,ℂ)) := by
  classical
  apply Dense.of_closure
  apply SchwartzMap.dense_hasCompactSupport.mono
  intro f hf
  let h := quotientSchwartz g f hg hf
  have htarget : SchwartzMap.smulLeftCLM ℂ (⇑(𝓕 (𝓕⁻ h) : 𝓢(V,ℂ))) g = f := by
    rw [FourierTransform.fourier_fourierInv_eq]
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth]
    change (f x / g x) * g x = f x
    exact div_mul_cancel₀ _ (hg x)
  have ht := modulatedApprox_tendsto g (𝓕⁻ h)
  rw [htarget] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall (modulatedApprox_mem_span g (𝓕⁻ h)))

end WignerPaperIFixedPacket
end
