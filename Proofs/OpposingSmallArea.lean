module
public import WignerOpposingTubeCoordinatesDot
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! A full retained low shell, before either position cutoff.
Its temporal area cancels the q⁻² from the Cartesian Gaussian. We can
estimate all detunings together without any derivatives of the mask. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Wigner.Opposing.Tube

variable {β q τ t γ₀ : ℝ} {m : ℝ × ℝ → ℂ}

structure LowMask (β q γ₀ : ℝ) (m : ℝ × ℝ → ℂ) : Prop where
  measurable : Measurable m
  bound : ∀ p, ‖m p‖ ≤ 1
  band : ∀ p, m p ≠ 0 → p.1 / q ∈ Icc (1/4:ℝ) 3 ∧
    0 < p.2 ∧ |gamma β p.1 p.2| ≤ γ₀

theorem detuning_width (hb : 0 < β) (hq : 0 < q) (hq' : q ≤ 1)
    (hτ : 0 < τ) (hu : τ ≤ 3*q) (ht : 0 < t)
    (hg : |gamma β τ t| ≤ 1) : |t-2| ≤ 30*β*q := by
  have h₁ : |τ + 2*gamma β τ t| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hτ,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₂ : (t-2)*(t+2) = 4*β*τ*(τ+2*gamma β τ t) := by
    linarith only [gamma_identity (t := t) hb.ne' hτ.ne']
  have h₃ : |t-2| * (t+2) ≤ 60*β*q := by
    rw [← abs_of_pos (by linarith : 0 < t+2),← abs_mul,h₂,abs_mul,
      abs_of_pos (by positivity : 0 < 4*β*τ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) h₁
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith only [h₃,mul_nonneg (abs_nonneg (t-2)) ht.le]

def lowBox (β q : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (3*q) ×ˢ Icc (2-30*β*q) (2+30*β*q)

theorem LowMask.subset (hm : LowMask β q γ₀ m) (hb : 0 < β) (hq : 0 < q)
    (hq' : q ≤ 1) (hg : γ₀ ≤ 1) : Function.support m ⊆ lowBox β q := by
  intro p hp
  obtain ⟨hz,ht,hγ⟩ := hm.band p hp
  have hτ : 0 < p.1 :=
    (div_pos_iff_of_pos_right hq).mp ((by norm_num : (0:ℝ) < 1/4).trans_le hz.1)
  have hu := (div_le_iff₀ hq).mp hz.2
  have he := abs_le.mp (detuning_width hb hq hq' hτ hu ht (hγ.trans hg))
  exact ⟨⟨hτ.le,hu⟩,by constructor <;> linarith only [he.1,he.2]⟩

def maskMeasure (m : ℝ × ℝ → ℂ) : Measure (Function.support m) :=
  volume.comap (Subtype.val : Function.support m → ℝ × ℝ)

theorem LowMask.volume_univ (hm : LowMask β q γ₀ m) :
    maskMeasure m univ = volume (Function.support m) := by
  rw [maskMeasure,comap_subtypeVal_apply (measurableSet_support hm.measurable),
    image_univ,Subtype.range_val]

theorem LowMask.finite (hm : LowMask β q γ₀ m) (hb : 0 < β) (hq : 0 < q)
    (hq' : q ≤ 1) (hg : γ₀ ≤ 1) : IsFiniteMeasure (maskMeasure m) := by
  constructor
  rw [hm.volume_univ]
  exact (measure_mono (hm.subset hb hq hq' hg)).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem LowMask.area (hm : LowMask β q γ₀ m) (hb : 0 < β) (hq : 0 < q)
    (hq' : q ≤ 1) (hg : γ₀ ≤ 1) : (maskMeasure m).real univ ≤ (180*β)*q^2 := by
  rw [measureReal_def,hm.volume_univ,← measureReal_def]
  refine (measureReal_mono (hm.subset hb hq hq' hg)
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top).trans_eq ?_
  rw [lowBox,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by positivity : 0 ≤ 3*q),
    Real.volume_real_Icc_of_le (by linarith [mul_pos hb hq] : 2-30*β*q ≤ 2+30*β*q)]
  ring

#print axioms detuning_width
#print axioms LowMask.area
end Flandrin.OpposingCutoff.Small
