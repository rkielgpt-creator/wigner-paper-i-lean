module
public import WignerCovariance
public import WeylOperator
public import WeylHS

@[expose] public section

/-!
# Weyl isometry and finite-area masks
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
The adjoint calculation follows Account 5's LocalizationSymmetry.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap ENNReal

open Wigner.Airy Wigner.Strip.Interior

variable {h : ℝ} (hh : 0 < h)

theorem weyl_hsSq (a : SymbolSpace) :
    hsSq (hermiteBasis hh) (weylOp hh a) = ENNReal.ofReal ((2*π*h)⁻¹ * ‖a‖ ^ 2) := by
  apply hsSq_of_entries hh
  intro i
  rw [weylOp_inner, weyl_entry]
  rfl

theorem weyl_compact (a : SymbolSpace) :
    IsCompactOperator (weylOp hh a) ∧ ‖weylOp hh a‖ ≤ √((2*π*h)⁻¹ * ‖a‖ ^ 2) :=
  compact_of_hsSq _ _ (by positivity) (weyl_hsSq hh a)

variable {K : Set ℂ} (hm : MeasurableSet K) (hv : volume K ≠ ∞)

def finiteMask := weylOp hh (indicatorConstLp 2 hm hv (1 : ℂ))

theorem finiteMask_inner (f g : WaveSpace) :
    inner ℂ g (finiteMask hh hm hv f) = ∫ z in K, wignerLp h f g z := by
  rw [finiteMask, weylOp_inner, ← integral_indicator hm]
  apply integral_congr_ae
  have he : ⇑(indicatorConstLp 2 hm hv (1 : ℂ)) =ᵐ[volume] K.indicator fun _ => (1 : ℂ) :=
    indicatorConstLp_coeFn
  filter_upwards [he] with z hz
  rw [hz]
  by_cases hK : z ∈ K <;> simp [hK]

theorem finiteMask_hsSq :
    hsSq (hermiteBasis hh) (finiteMask hh hm hv) =
      ENNReal.ofReal ((2*π*h)⁻¹ * volume.real K) := by
  rw [finiteMask, weyl_hsSq, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one,
    one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

theorem finiteMask_compact_selfAdjoint :
    IsCompactOperator (finiteMask hh hm hv) ∧ IsSelfAdjoint (finiteMask hh hm hv) := by
  refine ⟨(weyl_compact hh _).1, ?_⟩
  change ContinuousLinearMap.adjoint (finiteMask hh hm hv) = _
  ext f : 1
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, finiteMask_inner,
    finiteMask_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  exact (wignerLp_swap h g f z).symm

theorem finiteMask_eq_localization (hk : IsCompact K) :
    finiteMask hh hk.measurableSet hk.measure_lt_top.ne = localization hh hk := by
  ext f : 1
  apply ext_inner_left ℂ
  intro g
  rw [finiteMask_inner, localization_inner]

theorem localization_hsSq (hk : IsCompact K) :
    hsSq (hermiteBasis hh) (localization hh hk) =
      ENNReal.ofReal ((2*π*h)⁻¹ * volume.real K) := by
  rw [← finiteMask_eq_localization, finiteMask_hsSq]

#print axioms weyl_hsSq
#print axioms weyl_compact
#print axioms finiteMask_hsSq
#print axioms finiteMask_compact_selfAdjoint
#print axioms finiteMask_eq_localization
#print axioms localization_hsSq
end Wigner.Walk
