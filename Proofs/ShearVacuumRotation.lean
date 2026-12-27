module
public import ShearVacuumConjugation
public import CompareSwitch
public import SpatialLift
public import Rotation
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

open Matrix WignerPaperISteinStreet
open scoped Matrix
def flip (d : ℕ) : PhaseX d ≃ᵐ PhaseX d where
  toFun z i := ((z i).1,-(z i).2)
  invFun z i := ((z i).1,-(z i).2)
  left_inv z := by ext i <;> simp
  right_inv z := by ext i <;> simp
  measurable_toFun := by
    change Measurable (fun z : PhaseX d => fun i => ((z i).1,-(z i).2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : PhaseX d => fun i => ((z i).1,-(z i).2))
    fun_prop

theorem flip_preserving (d : ℕ) :
    MeasurePreserving (flip d) (phaseVolume d) (phaseVolume d) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,-z.2)
  have hf : MeasurePreserving f (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  refine ⟨(flip d).measurable,?_⟩
  change (Measure.pi (fun _ : Fin d => volume.prod volume)).map (fun x i => f (x i)) = _
  have : SigmaFinite ((volume.prod volume).map f) := by simp only [hf.map_eq]; infer_instance
  rw [Measure.pi_map_pi (f:=fun _ : Fin d => f) (fun _ => hf.measurable.aemeasurable)]
  simp_rw [hf.map_eq]
  rfl

def rotation (d : ℕ) (ε : ℝ) := sympP _ (modeRepeat_sympl d (shearTurn_det ε))

theorem rotation_apply (ε : ℝ) (x : PhaseX d) (i : Fin d) :
    rotation d ε x i = (√(paperB ε)*(x i).2, -(√(paperB ε))⁻¹*(x i).1) := by
  rw [rotation,sympP_apply]
  change ((modeRepeat d (shearTurn ε) *ᵥ splitP d x) (Sum.inl i),
          (modeRepeat d (shearTurn ε) *ᵥ splitP d x) (Sum.inr i)) = _
  simp [modeRepeat,shearTurn,fromBlocks_mulVec,Matrix.neg_mulVec,smul_mulVec,splitP,paperB,b]

def dilation (d : ℕ) (ε : ℝ) : Xspace d ≃ₗ[ℝ] Xspace d where
  toFun := fun x => (√(paperB ε))⁻¹ • x
  invFun := fun x => √(paperB ε) • x
  left_inv := fun x => smul_inv_smul₀ (Real.sqrt_pos.mpr (paperB_pos ε)).ne' x
  right_inv := fun x => inv_smul_smul₀ (Real.sqrt_pos.mpr (paperB_pos ε)).ne' x
  map_add' := fun x y => smul_add _ x y
  map_smul' := fun a x => smul_comm _ a x

def turn (d : ℕ) (ε : ℝ) := (quarterTurn d).trans (spatialUnitary (dilation d ε))

theorem rotation_lift (d : ℕ) (ε : ℝ) (f g : PhysicalH d) (z : PhaseX d) :
    wignerPhase (turn d ε f) (turn d ε g) z = wignerPhase f g (rotation d ε z) := by
  let c := √(paperB ε)
  have hc : 0 < c := Real.sqrt_pos.mpr (paperB_pos ε)
  have hdual (u : Xspace d) : dotPh (dilation d ε u) (c • pCoord z) = dotPh u (pCoord z) := by
    unfold dotPh
    apply Finset.sum_congr rfl
    intro i _
    change (c⁻¹ * u i) * (c * pCoord z i) = _
    field_simp
  have hx : qCoord (rotation d ε z) = c • pCoord z := by
    ext i
    rw [qCoord,rotation_apply]
    rfl
  have hy : pCoord (rotation d ε z) = -(dilation d ε (qCoord z)) := by
    ext i
    rw [pCoord,rotation_apply]
    change -(c⁻¹) * (z i).1 = -(c⁻¹ * (z i).1)
    rw [neg_mul]
  unfold wignerPhase turn
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    wigner_spatial_hilbert _ _ _ hdual,wigner_quarterTurn,hx,hy]

def exchange (d : ℕ) (ε : ℝ) := flip d ∘ rotation d ε

theorem exchange_preserving (d : ℕ) (ε : ℝ) :
    MeasurePreserving (exchange d ε) (phaseVolume d) (phaseVolume d) :=
  (flip_preserving d).comp (sympP_preserving _ (modeRepeat_sympl d (shearTurn_det ε)))

theorem exchange_emb (d : ℕ) (ε : ℝ) : MeasurableEmbedding (exchange d ε) :=
  (flip d).measurableEmbedding.comp
    (rotation d ε).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem exchange_apply (ε : ℝ) (x : PhaseX d) (i : Fin d) :
    exchange d ε x i = (√(paperB ε)*(x i).2, (√(paperB ε))⁻¹*(x i).1) := by
  change ((rotation d ε x i).1,-(rotation d ε x i).2) = _
  simp [rotation_apply]

theorem exchange_symbol (ε σ τ t : ℝ) (x : PhaseX d) :
    dampedShearSymbol (paperB ε) σ τ t (exchange d ε x) =
      dampedShearSymbol (paperB ε) σ τ t x := by
  have hb := paperB_pos ε
  have hs : 0 < √(paperB ε) := Real.sqrt_pos.mpr hb
  have hsq := Real.sq_sqrt hb.le
  have he : shearS (paperB ε) (exchange d ε x) = shearS (paperB ε) x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [exchange_apply]
    simp only [mul_pow, inv_pow,hsq]
    field_simp
    ring
  have ht : shearT (exchange d ε x) = shearT x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [exchange_apply]
    dsimp only
    field_simp
  rw [dampedShearSymbol,dampedShearSymbol,he,ht]

#print axioms exchange_symbol
#print axioms exchange_preserving
#print axioms rotation_lift
end Flandrin.OpposingGlobal.Swap