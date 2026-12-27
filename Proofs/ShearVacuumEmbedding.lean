module
public import ShearVacuumWeyl
@[expose] public section

/-! The physical embedding by normalized vacua and factorization of
the Weyl pairing before integration in frequency. -/

noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex FixedCount
open scoped ComplexInnerProductSpace
variable {n d : ℕ}

theorem fst_preserving (d n : ℕ) : QuasiMeasurePreserving
    (fun x => (splitVec d n x).1) volume volume := by
  have h : QuasiMeasurePreserving Prod.fst
      (volume : Measure (Vec d × Vec n)) (volume : Measure (Vec d)) :=
    Measure.quasiMeasurePreserving_fst
  exact h.comp (splitVec_volume d n).quasiMeasurePreserving

def appendWave (d : ℕ) (u : PhysicalH n) : PhysicalH d →ₗ[ℂ] PhysicalH (d+n) where
  toFun f := blockLp f u
  map_add' f g := by
    apply Lp.ext
    filter_upwards [blockLp_ae (f+g) u,blockLp_ae f u,blockLp_ae g u,
      Lp.coeFn_add (blockLp f u) (blockLp g u),(fst_preserving d n).ae (Lp.coeFn_add f g)]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at h₄ h₅
    rw [h₁,h₄,h₂,h₃,blockWave,blockWave,blockWave,h₅,add_mul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [blockLp_ae (c • f) u,blockLp_ae f u,Lp.coeFn_smul c (blockLp f u),
      (fst_preserving d n).ae (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply, smul_eq_mul] at h₃ h₄
    rw [RingHom.id_apply,h₁,h₃,h₂,blockWave,blockWave,h₄,mul_assoc]

def embed (d n : ℕ) : PhysicalH d →ₗᵢ[ℂ] PhysicalH (d+n) :=
  (appendWave d (vacuum n)).isometryOfInner (by
    intro f g
    change ⟪blockLp f (vacuum n),blockLp g (vacuum n)⟫ = _
    rw [blockLp_inner,inner_self_eq_norm_sq_to_K,vacuum,vacuum_norm]
    simp)

def joinPhase (n : ℕ) : PhaseX n ≃ᵐ Pair n :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)

theorem join_volume (n : ℕ) : MeasurePreserving (joinPhase n) (phaseVolume n) volume :=
  volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)

theorem split_symbol (b : ℝ) (s : ℂ) (t : ℝ) (x : PhaseX (d+n)) :
    symbol b s t x = symbol b s t (splitPhase d n x).1 *
      symbol b s t ((joinPhase n).symm (splitPhase d n x).2) := by
  rw [symbol_prod,Fin.prod_univ_add,symbol_prod,symbol_prod]
  rfl

theorem matrix_element (b : ℝ) (s : ℂ) (t : ℝ) (n : ℕ) (f g : PhysicalH d) :
    (∫ x, symbol b s t x * wignerPhase (embed d n f) (embed d n g) x ∂phaseVolume (d+n)) =
      (∫ x, symbol b s t x * wignerPhase f g x ∂phaseVolume d) * moment b s t ^ n := by
  simp_rw [split_symbol (d:=d) (n:=n) b s t]
  have h := wignerPhase_blocks_integral f g (vacuum n) (vacuum n) (symbol b s t)
    (fun y => symbol b s t ((joinPhase n).symm y))
  refine h.trans ?_
  congr 1
  rw [← (join_volume n).integral_comp',← vacuum_element]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

#print axioms matrix_element
end Flandrin.ShearVacuum
