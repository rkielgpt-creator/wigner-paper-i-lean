module
public import OpposingCompGainDetuning

@[expose] public section

/-! Additivity on a partition of the actual bands and removal of
the tiny projection on the simultaneous localization range. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d C D M e a₁ c₁ L c₀ K τ : ℝ} {j : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}
variable {J T : Finset Triple} {I : Finset ℤ}

theorem band_square_merge (P : Triple → Prop) [DecidablePred P]
    (h : BandSquare G M I (J.filter P) C)
    (h' : BandSquare G M I (J.filter (fun p => ¬ P p)) D) : BandSquare G M I J (C+D) := by
  refine (h.add h').congr ?_
  intro i hi ℓ v f
  exact (sub_eq_iff_eq_add'.mp (scalarFiberPair_filter _ _ _ _ _ _ _ P)).symm

theorem gain_restrict (h : GainEstimate G M J C) (ht : T ⊆ J) :
    GainEstimate G M T C := fun p hp => h p (ht hp)

theorem simultaneous_input_floor (hM : 0 < M) (p : Triple)
    (ha : dyadic p.2.2 ≤ a) (hρ : dyadic p.2.2 ≤ 1)
    (hs : 1 ≤ (dyadicParams M p).M) :
    tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a := by
  have hq := dyadic_pos p.1
  have hr := dyadic_pos p.2.2
  change 1 ≤ M * dyadic p.1 * dyadic p.2.2^2 at hs
  have hl : 1 ≤ M * dyadic p.1 := hs.trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hρ))
  have ht : 1 ≤ M * dyadic p.1 * a := hs.trans (mul_le_mul_of_nonneg_left
    ((show dyadic p.2.2^2 ≤ dyadic p.2.2 by nlinarith).trans ha) (by positivity))
  rw [tinyEnergy,div_le_iff₀ (by positivity)]
  refine (one_le_mul_of_one_le_of_one_le hs (one_le_mul_of_one_le_of_one_le hl ht)).trans_eq ?_
  simp only [inputScale,dyadicParams]
  ring

theorem simultaneous_truncate (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (h : ∀ p ∈ J, dyadic p.2.2 ≤ a ∧ dyadic p.2.2 ≤ 1 ∧ 1 ≤ (dyadicParams M p).M)
    (hb : SquarePair I (fun i ℓ v f =>
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i (ℓ+1) v f) C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J C := by
  refine hb.congr ?_
  intro i hi ℓ v f
  have ht (p) (hp : p ∈ J) := simultaneous_input_floor hM p
    (h p hp).1 (h p hp).2.1 (h p hp).2.2
  exact (actual_profile_restrict hh _ _ _ _ _ _ _ _ _ hM ht i _ v _ _
    (tiny_sections M i f).2.2.2.2.2).symm

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
