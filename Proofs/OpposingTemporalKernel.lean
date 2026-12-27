module
public import OpposingGramDecay
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Realize the frequency kernel as an
analysis operator on L² of the energy interval. Recover its Gram kernel
and apply the temporal Schur estimate to the actual integral.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingGram
open scoped Interval ComplexConjugate InnerProductSpace

attribute [local instance] Measure.Subtype.measureSpace

abbrev energy (a b : ℝ) : Type := Lp ℂ 2 (volume : Measure (Icc a b))

def applyKernel {a b : ℝ} (K : ℝ → ℝ → ℂ) (u : energy a b) (x : ℝ) :=
  ∫ w : Icc a b, K x w * u w

variable {a b : ℝ} {K : ℝ → ℝ → ℂ}

theorem kernel_vectors (a b : ℝ) (hc : Continuous (Function.uncurry K))
    {S : Set ℝ} (hs : IsCompact S) (hk : ∀ x ∉ S, ∀ w ∈ Icc a b, K x w = 0) :
    ∃ F : ℝ → energy a b, MemLp F 2 ∧ ∀ x, ∀ᵐ w : Icc a b, F x w = conj (K x w) := by
  let k : C(ℝ × Icc a b,ℂ) :=
    ⟨fun p => conj (K p.1 p.2), Complex.conjCLE.continuous.comp
      (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))⟩
  have : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  let J := ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure (Icc a b)) ℂ
  let F (x : ℝ) := J (k.curry x)
  have hF : Continuous F := J.continuous.comp k.curry.continuous
  have hsup : HasCompactSupport F := by
    apply HasCompactSupport.intro hs
    intro x hx
    have he : k.curry x = 0 := by
      ext w
      change conj (K x w) = 0
      rw [hk x hx w w.property,map_zero]
    exact (congrArg J he).trans (map_zero J)
  refine ⟨F,hF.memLp_of_hasCompactSupport hsup,fun x => ?_⟩
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (k.curry x)

theorem apply_eq {F : ℝ → energy a b} (hF : ∀ x, ∀ᵐ w : Icc a b, F x w = conj (K x w))
    (u : energy a b) :
    applyKernel K u = fun x => ⟪F x,u⟫_ℂ := by
  funext x
  rw [applyKernel,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF x] with w hw
  rw [RCLike.inner_apply', hw, starRingEnd_self_apply]

theorem gram_eq (hab : a ≤ b) {F : ℝ → energy a b}
    (hF : ∀ x, ∀ᵐ w : Icc a b, F x w = conj (K x w)) (x y : ℝ) :
    ⟪F x,F y⟫_ℂ = ∫ w in a..b, K x w * conj (K y w) := by
  rw [L2.inner_def,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [hF x,hF y] with w hx hy
  rw [RCLike.inner_apply',hx,hy,starRingEnd_self_apply]

theorem temporal_kernel (hab : a ≤ b) (hc : Continuous (Function.uncurry K))
    {S : Set ℝ} (hs : IsCompact S) (hk : ∀ x ∉ S, ∀ w ∈ Icc a b, K x w = 0)
    {C L ρ p : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hρ : 0 < ρ) (hp : 0 < p)
    (h : ∀ x y, ‖∫ w in a..b, K x w * conj (K y w)‖ ≤
      C * L * ρ^2 / (1 + L * ρ^2 * |x-y| / p)^2)
    (u : energy a b) :
    MemLp (applyKernel K u) 2 ∧ ltwo (applyKernel K u) ≤ √(C*π*p) * ‖u‖ := by
  obtain ⟨F,hF,he⟩ := kernel_vectors a b hc hs hk
  rw [apply_eq he]
  refine ⟨hF.inner_const u,temporal_analysis hF hC hL hρ hp ?_ u⟩
  intro x y
  rw [gram_eq hab he]
  exact h x y

#print axioms kernel_vectors
#print axioms gram_eq
#print axioms temporal_kernel
end Flandrin.OpposingTemporal
