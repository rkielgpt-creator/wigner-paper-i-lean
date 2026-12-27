module
public import FixedCountProducts
public import PhaseMeas
public import Weyl
@[expose] public section

/-! Tensor products in the physical Hilbert space. The phase-space
decomposition uses the canonical product Lebesgue measure. -/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Complex Matrix
open scoped ComplexConjugate ComplexInnerProductSpace
variable {d n : ℕ}

theorem blockWave_memLp (f : PhysicalH d) (u : FlatSpace n) :
    MemLp (blockWave f u) 2 volume := by
  let T := fun y : Vec d × Vec n => f y.1 * u y.2
  have hm : Measurable T :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  have hT : MemLp T 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,Measure.volume_eq_prod]
    simpa only [T,norm_mul,mul_pow] using
      (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp u).norm.integrable_sq
  exact hT.comp_measurePreserving (splitVec_volume d n)

def blockLp (f : PhysicalH d) (u : FlatSpace n) : PhysicalH (d+n) :=
  (blockWave_memLp f u).toLp _

theorem blockLp_ae (f : PhysicalH d) (u : FlatSpace n) :
    ⇑(blockLp f u) =ᵐ[volume] blockWave f u := (blockWave_memLp f u).coeFn_toLp

theorem blockLp_inner (f g : PhysicalH d) (u v : FlatSpace n) :
    ⟪blockLp f u,blockLp g v⟫ = ⟪f,g⟫ * ⟪u,v⟫ := by
  simp only [L2.inner_def]
  rw [← integral_prod_mul,← Measure.volume_eq_prod,← (splitVec_volume d n).integral_comp']
  apply integral_congr_ae
  filter_upwards [blockLp_ae f u,blockLp_ae g v] with x h₁ h₂
  rw [h₁,h₂]
  simp only [blockWave,RCLike.inner_apply,map_mul]
  ring

/-- Split the physical phase coordinate into oscillator pairs and one
position vector and one momentum vector for the flat block. -/
def splitPhase (d n : ℕ) : PhaseX (d+n) ≃ᵐ PhaseX d × Pair n :=
  ((MeasurableEquiv.arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl (ℝ × ℝ))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => ℝ × ℝ))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PhaseX d))
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))

theorem splitPhase_volume (d n : ℕ) :
    MeasurePreserving (splitPhase d n) (phaseVolume (d+n)) ((phaseVolume d).prod volume) :=
  ((MeasurePreserving.id (volume : Measure (PhaseX d))).prod
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n))).comp
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => ℝ × ℝ)).comp
        (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl (ℝ × ℝ))
          (MeasurePreserving.id volume)))

theorem wignerPhase_blocks (f g : PhysicalH d) (u v : FlatSpace n) (x : PhaseX (d+n)) :
    wignerPhase (blockLp f u) (blockLp g v) x =
    wignerPhase f g (splitPhase d n x).1 *
      wignerN u v (splitPhase d n x).2.1 (splitPhase d n x).2.2 := by
  rw [wignerPhase,wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
    ← wigner_hilbert _ _ _ _ (blockLp_ae f u) (blockLp_ae g v), wignerN_blocks]
  rfl

theorem wignerPhase_blocks_integrable (f g : PhysicalH d) (u v : FlatSpace n)
    (hf : Integrable (wignerPhase f g) (phaseVolume d))
    (hu : Integrable (fun y : Pair n => wignerN u v y.1 y.2) volume) :
    Integrable (wignerPhase (blockLp f u) (blockLp g v)) (phaseVolume (d+n)) := by
  refine ((splitPhase_volume d n).integrable_comp_of_integrable (hf.mul_prod hu)).congr ?_
  exact Eventually.of_forall fun x => (wignerPhase_blocks f g u v x).symm

theorem wignerPhase_blocks_integral (f g : PhysicalH d) (u v : FlatSpace n)
    (A : PhaseX d → ℂ) (B : Pair n → ℂ) :
    (∫ x, (A (splitPhase d n x).1 * B (splitPhase d n x).2) *
      wignerPhase (blockLp f u) (blockLp g v) x ∂phaseVolume (d+n)) =
      (∫ y, A y * wignerPhase f g y ∂phaseVolume d) *
      (∫ y, B y * wignerN u v y.1 y.2) := by
  let _ : SFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  rw [← integral_prod_mul,← (splitPhase_volume d n).integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  rw [wignerPhase_blocks]
  ring

#print axioms blockLp_inner
#print axioms splitPhase_volume
#print axioms wignerPhase_blocks
#print axioms wignerPhase_blocks_integrable
#print axioms wignerPhase_blocks_integral
end Flandrin.FixedCount
