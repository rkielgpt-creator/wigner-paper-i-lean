module
public import OpposingShellOrdered
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

abbrev Space (μ : Measure X) := Lp ℂ 2 μ
abbrev Unitary (μ : Measure X) := Space μ ≃ₗᵢ[ℂ] Space μ

structure Symbol (X : Type*) [MeasurableSpace X] where
  value : X → ℂ
  measurable : Measurable value
  bound : ∀ x, ‖value x‖ ≤ 1

namespace Symbol

variable (m : Symbol X)

def starSymbol : Symbol X where
  value x := conj (m.value x)
  measurable := Complex.conjCLE.continuous.measurable.comp m.measurable
  bound x := by rw [Complex.norm_conj]; exact m.bound x

theorem mem (f : Space μ) : MemLp (fun x => m.value x * f x) 2 μ := by
  have hf := Lp.memLp f
  apply hf.mono (m.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact ae_of_all _ fun x => by rw [Pi.mul_apply,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (m.bound x)

def action (f : Space μ) : Space μ := (m.mem f).toLp _

theorem ae_action (f : Space μ) : ∀ᵐ x ∂μ, m.action f x = m.value x * f x :=
  (m.mem f).coeFn_toLp

def linear (μ : Measure X) : Space μ →ₗ[ℂ] Space μ where
  toFun := m.action
  map_add' f g := by
    apply Lp.ext
    filter_upwards [m.ae_action (f+g),m.ae_action f,m.ae_action g,
      Lp.coeFn_add f g,Lp.coeFn_add (m.action f) (m.action g)] with x hs hf hg hu hv
    rw [hs,hu,hv,Pi.add_apply,Pi.add_apply,hf,hg,mul_add]
  map_smul' c f := by
    change m.action (c • f) = c • m.action f
    apply Lp.ext
    filter_upwards [m.ae_action (c • f),m.ae_action f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (m.action f)] with x hs hf hu hv
    rw [hs,hu,hv,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem norm_action (f : Space μ) : ‖m.action f‖ ≤ 1*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.ae_action f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (m.bound x) (norm_nonneg _)

def position (μ : Measure X) : Space μ →L[ℂ] Space μ :=
  (m.linear μ).mkContinuous 1 m.norm_action

def cutoff (U : Unitary μ) : Space μ →L[ℂ] Space μ :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp ((m.position μ).comp U.toLinearIsometry.toContinuousLinearMap)

theorem apply_cutoff (U : Unitary μ) (f : Space μ) : U (m.cutoff U f) = m.action (U f) :=
  U.apply_symm_apply _

theorem norm_cutoff (U : Unitary μ) : ‖m.cutoff U‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one ?_
  intro f
  rw [← U.norm_map (m.cutoff U f),m.apply_cutoff]
  exact (m.norm_action _).trans_eq (by rw [U.norm_map])

theorem adjoint_cutoff (U : Unitary μ) : adjoint (m.cutoff U) = m.starSymbol.cutoff U := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [adjoint_inner_left,← U.inner_map_map f,← U.inner_map_map _ g,
    m.apply_cutoff,m.starSymbol.apply_cutoff,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.ae_action (U g),m.starSymbol.ae_action (U f)] with x hg hf
  rw [hg,hf,RCLike.inner_apply',RCLike.inner_apply']
  simp only [starSymbol,map_mul,starRingEnd_self_apply]
  ring

theorem commute (l : Symbol X) (U : Unitary μ) :
    (m.cutoff U).comp (l.cutoff U) = (l.cutoff U).comp (m.cutoff U) := by
  apply ContinuousLinearMap.ext
  intro f
  apply U.injective
  simp only [comp_apply,apply_cutoff]
  apply Lp.ext
  filter_upwards [m.ae_action (l.action (U f)),l.ae_action (m.action (U f)),
    m.ae_action (U f),l.ae_action (U f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

end Symbol

end Flandrin.OpposingShell
