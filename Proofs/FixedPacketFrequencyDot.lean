module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! # Finite frequency quadrature for the actual Schwartz topology

The Fourier-inversion density argument in Paper I, supplement §1.6.
The quantizer is a finite-range, nearest-point simple function. No integral
with values in the Schwartz space is used. -/
noncomputable section
namespace WignerPaperIFixedPacket
open MeasureTheory Filter Set Real Complex VectorFourier Function
open scoped FourierTransform ContDiff Topology RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def quantize (n : ℕ) : SimpleFunc V V :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ 0) n

theorem quantize_tendsto (x : V) :
    Tendsto (fun n => quantize n x) atTop (𝓝 x) := by
  simpa [quantize] using
    (SimpleFunc.tendsto_approxOn (f := id) measurable_id (s := (univ : Set V))
      (y₀ := 0) (mem_univ 0) (x := x) (by simp))

theorem quantize_norm (n : ℕ) (x : V) :
    ‖quantize n x‖ ≤ 2 * ‖x‖ := by
  simpa [quantize, two_mul] using
    (SimpleFunc.norm_approxOn_zero_le (f := id) measurable_id (s := (univ : Set V))
      (mem_univ 0) x n)

theorem quantize_dist (n : ℕ) (x : V) :
    ‖x - quantize n x‖ ≤ ‖x‖ := by
  have h := SimpleFunc.nnNorm_approxOn_le (f := id) measurable_id
    (s := (univ : Set V)) (y₀ := (0:V)) (mem_univ 0) x n
  have h' : ‖quantize n x - x‖ ≤ ‖x‖ := by
    simpa [quantize] using NNReal.coe_le_coe.mpr h
  simpa [norm_sub_rev] using h'


section
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def phase (ξ x : V) : ℂ := (Real.fourierChar (-inner ℝ ξ x) : ℂ)

theorem phase_norm (ξ x : V) : ‖phase ξ x‖ = 1 := by
  unfold phase
  exact Circle.norm_coe _

theorem phase_cont (ξ : V) : Continuous (phase ξ) := by
  change Continuous (fun x => Complex.exp (↑(2 * Real.pi * (-inner ℝ ξ x)) * Complex.I))
  fun_prop

theorem phase_smooth (ξ : V) : ContDiff ℝ ∞ (phase ξ) := by
  change ContDiff ℝ ∞ (fun x => Complex.exp (Complex.ofRealCLM (2 * Real.pi * (-inner ℝ ξ x)) * Complex.I))
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ ξ).contDiff.neg)).mul contDiff_const).cexp

theorem phase_dist (ξ η x : V) :
    ‖phase ξ x - phase η x‖ ≤ (2 * Real.pi) * ‖ξ - η‖ * ‖x‖ := by
  have h : ‖(Real.fourierChar (-inner ℝ ξ x) : ℂ) -
      (Real.fourierChar (-inner ℝ η x) : ℂ)‖ ≤
      (2 * Real.pi) * ‖(-inner ℝ ξ x) - (-inner ℝ η x)‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (univ : Set ℝ)) (f := fun t : ℝ => (Real.fourierChar t : ℂ))
      (fun t _ => (Real.hasDerivAt_fourierChar t).differentiableAt)
    · intro t _
      rw [Real.deriv_fourierChar]
      simp
    · exact convex_univ
    · exact mem_univ _
    · exact mem_univ _
  have h' : ‖(-inner ℝ ξ x) - (-inner ℝ η x)‖ ≤ ‖ξ - η‖ * ‖x‖ := by
    rw [show -inner ℝ ξ x - -inner ℝ η x = -inner ℝ (ξ-η) x by
      rw [inner_sub_left]; ring, norm_neg, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  exact h.trans (by
    rw [mul_assoc (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left h' (by positivity))

/-- The tensor of derivatives of a character, without its unit phase. -/
def phaseJet (k : ℕ) (ξ : V) : V [×k]→L[ℝ] ℂ :=
  fourierPowSMulRight (innerSL ℝ) (fun _ : V => (1:ℂ)) ξ k

theorem phaseJet_cont (k : ℕ) : Continuous (phaseJet (V:=V) k) := by
  exact continuous_const.fourierPowSMulRight (innerSL ℝ) k

theorem phaseJet_norm (k : ℕ) (ξ : V) :
    ‖phaseJet k ξ‖ ≤ (2 * Real.pi * ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖)^k * ‖ξ‖^k := by
  simpa [phaseJet] using
    (norm_fourierPowSMulRight_le (innerSL ℝ) (fun _ : V => (1:ℂ)) ξ k)

end

theorem phase_iteratedFDeriv (k : ℕ) (ξ x : V) :
    iteratedFDeriv ℝ k (phase ξ) x = phase ξ x • phaseJet k ξ := by
  let L : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let f : V → ℂ := fun _ => 1
  have hF : fourierIntegral 𝐞 (Measure.dirac ξ) L.toLinearMap₁₂ f = phase ξ := by
    ext y
    simp [fourierIntegral, integral_dirac, f, L, phase, Circle.smul_def]
    rfl
  have h := VectorFourier.iteratedFDeriv_fourierIntegral (μ := Measure.dirac ξ)
    (N := (⊤ : ℕ∞)) L (f := f)
    (fun j _ => integrable_dirac (by simp [f])) continuous_const.aestronglyMeasurable
    (n := k) (by simp)
  rw [hF] at h
  rw [h]
  simp [fourierIntegral, integral_dirac, phase, phaseJet, L, f, Circle.smul_def]
  rfl


section Fiber
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def fiberWeight (f : V → ℂ) (q : SimpleFunc V V) (a : V) : ℂ :=
  ∫ ξ in q ⁻¹' {a}, f ξ

/-- Exact finite partition of the ordinary vector integral. -/
theorem integral_fiber (f : V → ℂ) (hf : Integrable f) (q : SimpleFunc V V)
    (K : V → F) :
    (∫ ξ, f ξ • K (q ξ)) = ∑ a ∈ q.range, fiberWeight f q a • K a := by
  classical
  let C : V → Set V := fun a => q ⁻¹' {a}
  have hm (a : V) : MeasurableSet (C a) := q.measurable (measurableSet_singleton a)
  have hdis : Set.Pairwise (↑q.range : Set V) (Disjoint on C) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    have hxa : q x = a := by simpa [C] using hx
    have hxb : q x = b := by simpa [C] using hy
    exact hab (hxa.symm.trans hxb)
  have hu : (⋃ a ∈ q.range, C a) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨q x, q.mem_range_self x, by simp [C]⟩
  have hEq (a : V) :
      Set.EqOn (fun ξ => f ξ • K (q ξ)) (fun ξ => f ξ • K a) (C a) := by
    intro ξ hξ
    have : q ξ = a := by simpa [C] using hξ
    simp only [this]
  have hi (a : V) : IntegrableOn (fun ξ => f ξ • K (q ξ)) (C a) := by
    apply (hf.smul_const (K a)).integrableOn.congr_fun
    · exact (hEq a).symm
    · exact hm a
  calc
    (∫ ξ, f ξ • K (q ξ)) =
      ∫ ξ in ⋃ a ∈ q.range, C a, f ξ • K (q ξ) := by rw [hu, setIntegral_univ]
    _ = ∑ a ∈ q.range, ∫ ξ in C a, f ξ • K (q ξ) :=
      integral_biUnion_finset q.range (fun a _ => hm a) hdis (fun a _ => hi a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [setIntegral_congr_fun (hm a) (hEq a), integral_smul_const]
      rfl
end Fiber

end WignerPaperIFixedPacket
end
