module
public import FixedCountDamping
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Slicing boxes along an arbitrary coordinate -/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open MeasureTheory
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem Z_continuous : Continuous (Z (ρ := ρ)) := by
  unfold Z
  exact continuous_finsetSum _ fun j _ => Continuous.log (by fun_prop) (fun x => by positivity)

theorem scalar_continuousOn {P : (ι → ℝ) → ℝ} (hp : Continuous P)
    (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ : ι → ℝ) {s : Set (ι → ℝ)}
    (hs : ∀ t ∈ s, ∀ i, t i ≠ 0) :
    ContinuousOn (scalar P a E θ) s := by
  have hr : Continuous (rows a) := by unfold rows;fun_prop
  have hz : Continuous (fun t => Z (rows a t)) := Z_continuous.comp hr
  unfold scalar
  refine ContinuousOn.div₀ (Continuous.continuousOn ?_) (by fun_prop) ?_
  · unfold Ψ
    fun_prop
  · exact fun t ht => Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun i _ => hs t ht i)

theorem box_volume {l u : ι → ℝ} (hl : ∀ i, u i - l i ≤ 1) :
    volume.real (Set.Icc l u) ≤ 1 := by
  rw [Measure.real,Real.volume_Icc_pi,ENNReal.toReal_prod]
  apply Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
  exact fun i _ => by rw [ENNReal.toReal_ofReal'];exact max_le (hl i) zero_le_one

theorem box_trivial (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ : ι → ℝ)
    {l u : ι → ℝ} (hl : ∀ i, u i - l i ≤ 1)
    (hs : ∀ t ∈ Set.Icc l u, ∀ i, 1 ≤ |t i|) :
    ‖∫ t in Set.Icc l u, scalar P a E θ t‖ ≤ 1 := by
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun t ht => scalar_le_one _ _ _ _ t (hs t ht))).trans ?_
  rw [one_mul]
  exact box_volume hl

variable {m : ℕ}

def slice (j : Fin (m+1)) (x : ℝ) (w : Vec m) : Vec (m+1) :=
  j.insertNth (α := fun _ => ℝ) x w

def omitAt (j : Fin (m+1)) (t : Vec (m+1)) : Vec m := fun i => t (j.succAbove i)

theorem slice_self (j : Fin (m+1)) (x : ℝ) (w : Vec m) : slice j x w j = x :=
  j.insertNth_apply_same _ _

theorem slice_side (j : Fin (m+1)) (x : ℝ) (w : Vec m) (i : Fin m) :
    slice j x w (j.succAbove i) = w i := j.insertNth_apply_succAbove _ _ _

theorem slice_update (j : Fin (m+1)) (x y : ℝ) (w : Vec m) :
    Function.update (slice j x w) j y = slice j y w := by
  apply funext
  rw [j.forall_iff_succAbove]
  exact ⟨by rw [Function.update_self, slice_self],fun i => by
    rw [Function.update_of_ne (j.succAbove_ne i),slice_side,slice_side]⟩

theorem slice_mem (j : Fin (m+1)) (x : ℝ) (w : Vec m) (l u : Vec (m+1)) :
    slice j x w ∈ Set.Icc l u ↔
      x ∈ Set.Icc (l j) (u j) ∧ w ∈ Set.Icc (omitAt j l) (omitAt j u) := by
  simp only [Set.mem_Icc,Pi.le_def, j.forall_iff_succAbove, slice_self, slice_side, omitAt]
  exact and_and_and_comm

theorem integral_slice {f : Vec (m+1) → ℂ} (j : Fin (m+1)) {l u : Vec (m+1)}
    (hf : IntegrableOn f (Set.Icc l u)) :
    (∫ t in Set.Icc l u, f t) = ∫ w in Set.Icc (omitAt j l) (omitAt j u),
        ∫ x in Set.Icc (l j) (u j), f (slice j x w) := by
  let e : ℝ × Vec m ≃ᵐ Vec (m+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm _
  have hs : e ⁻¹' Set.Icc l u = Set.Icc (l j) (u j) ×ˢ Set.Icc (omitAt j l) (omitAt j u) := by
    ext p
    exact slice_mem j p.1 p.2 l u
  have hr := hp.restrict_preimage (s := Set.Icc l u) measurableSet_Icc
  have hi := (hr.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hr.integral_comp' f,hs,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [hs,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact integral_prod_symm (f ∘ e) hi

theorem sliced_bound {f : Vec (m+1) → ℂ} (j : Fin (m+1)) {l u : Vec (m+1)}
    (hf : IntegrableOn f (Set.Icc l u)) (hl : ∀ i, u i - l i ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ w ∈ Set.Icc (omitAt j l) (omitAt j u),
      ‖∫ x in Set.Icc (l j) (u j), f (slice j x w)‖ ≤ B) :
    ‖∫ t in Set.Icc l u, f t‖ ≤ B := by
  rw [integral_slice j hf]
  exact (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top h).trans
    (mul_le_of_le_one_right hb (box_volume fun i => hl (j.succAbove i)))

#print axioms integral_slice
#print axioms box_trivial
end Flandrin.FixedCount.Oscillator
