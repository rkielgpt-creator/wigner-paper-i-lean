module
public import OpposingSmallAssembly
public import OpposingShellTransfer

@[expose] public section

/-! §§6.8–6.9. An exact physical identification of the extra left
Fourier multiplier used in the shell bounds. The physical scale is
fixed at one, independent of the shell and of the level. -/
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory InverseCutoff OpposingGlobal OpposingGlobal.Swap
open OpposingCutoff.Small
open scoped FourierTransform Real

def physicalCoordinates (T : PhysOp 4) : Operator Four :=
  normalized (scaler 4 one_pos) T

theorem physicalCoordinates_comp (S T : PhysOp 4) :
    physicalCoordinates (S.comp T) = (physicalCoordinates S).comp (physicalCoordinates T) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [physicalCoordinates,normalized_apply,ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem physicalCoordinates_norm (T : PhysOp 4) : ‖physicalCoordinates T‖ = ‖T‖ := by
  let U := scaler 4 one_pos
  change ‖(U : PhysicalH 4 →L[ℂ] Data Four).comp
    (T.comp (U.symm : Data Four →L[ℂ] PhysicalH 4))‖ = ‖T‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem physicalCoordinates_sum {ι : Type*} (I : Finset ι) (T : ι → PhysOp 4) :
    ‖∑ i ∈ I, T i‖ = ‖∑ i ∈ I, physicalCoordinates (T i)‖ := by
  rw [← physicalCoordinates_norm]
  apply congrArg norm
  apply ContinuousLinearMap.ext
  intro f
  simp only [physicalCoordinates,normalized_apply,op_sum_apply,map_sum]

def swapSymbol (ε : ℝ) (w : Cutoff 4) : Symbol Four where
  value ξ := (w.fn (√(paperB ε) • scaleFrequency 4 one_pos ξ.ofLp) : ℂ)
  measurable := by
    apply Complex.measurable_ofReal.comp
    apply w.meas.comp
    have h : Continuous (fun ξ : Four => ξ.ofLp) := PiLp.continuous_ofLp 2 _
    have hg : Continuous (fun ξ : Four => scaleFrequency 4 one_pos ξ.ofLp) :=
      (scaleFrequency 4 one_pos).toContinuousLinearEquiv.continuous.comp h
    exact ((continuous_const (y := √(paperB ε))).smul hg).measurable
  bound ξ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact w.bound _

/-- The physical transpose-rotation is the same Fourier multiplier
used in double-shell synthesis, including the 2π frequency factor. -/
theorem physicalCoordinates_transform (ε : ℝ) (w : Cutoff 4) :
    physicalCoordinates (transform 4 ε w.position) = freqOp (swapSymbol ε w) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (pl Four).injective
  rw [freqOp,Symbol.apply_cutoff]
  let U := scaler 4 one_pos
  let g := U.symm f
  let A := scaleFrequency 4 one_pos
  let T := transform 4 ε w.position
  have hgf : scaler 4 one_pos g = f := U.apply_symm_apply f
  have h₀ := scaler_fourier_ae one_pos g
  rw [hgf] at h₀
  have h₁ := scaler_fourier_ae one_pos (T g)
  have h₂ := (PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.ae
    ((spatial_nonsingular A).ae (w.transformed_position ε g))
  apply Lp.ext
  filter_upwards [h₀,h₁,h₂,(swapSymbol ε w).ae_action (pl Four f)] with ξ hξ hη h hu
  rw [hu]
  change forward 4 (T g) (A ξ.ofLp) =
    (w.fn (√(paperB ε) • A ξ.ofLp):ℂ) * forward 4 g (A ξ.ofLp) at h
  change (𝓕 (scaler 4 one_pos (T g)) : Data Four) ξ =
    (w.fn (√(paperB ε) • A ξ.ofLp):ℂ) * (𝓕 f : Data Four) ξ
  unfold A at h ⊢
  rw [hη,hξ,h,mul_left_comm]

theorem swap_left (ε : ℝ) (P : ℤ → Cutoff 4) (Q : ℤ → Symbol Four) :
    Left (fun i => physicalCoordinates (transform 4 ε (P i).position)) Q := by
  simp only [physicalCoordinates_transform]
  exact Left.of_symbol (fun i => swapSymbol ε (P i)) Q

#print axioms physicalCoordinates_norm
#print axioms physicalCoordinates_sum
#print axioms physicalCoordinates_transform
#print axioms swap_left
end Flandrin.OpposingShell
