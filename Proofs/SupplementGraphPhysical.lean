module
public import SupplementGraphDiagonal
public import WignerSupplementGraphInverseDot
public import WignerSupplementGraphTransportDot

@[expose] public section

/-! # The physical oscillator domain in Hermite coordinates -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator
open scoped ComplexInnerProductSpace

variable {d : ℕ} {c C : ℝ}

def synth (d : ℕ) : FockH d ≃L[ℝ] PhysicalH d :=
  let e := supplementBargmannEquivDot d
  { toLinearEquiv := {
      toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := e.symm.map_add
      map_smul' := (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul }
    continuous_toFun := e.symm.continuous
    continuous_invFun := e.continuous }

theorem synth_norm (x : FockH d) : ‖synth d x‖ = ‖x‖ :=
  (supplementBargmannEquivDot d).symm.norm_map x

theorem synth_symm_norm (x : PhysicalH d) : ‖(synth d).symm x‖ = ‖x‖ :=
  (supplementBargmannEquivDot d).norm_map x

theorem synth_inner (x y : FockH d) : ⟪synth d x,synth d y⟫ = ⟪x,y⟫ :=
  (supplementBargmannEquivDot d).symm.inner_map_map x y

def embed (hd : 0 < d) : FockH d →L[ℝ] PhysicalH d :=
  (synth d).toContinuousLinearMap.comp ((oscillatorGraphEmbeddingDot d hd).restrictScalars ℝ)

theorem embed_apply (hd : 0 < d) (x : FockH d) :
    embed hd x = synth d (oscillatorGraphEmbeddingDot d hd x) := rfl

theorem embed_injective (hd : 0 < d) : Function.Injective (embed hd) :=
  (synth d).injective.comp
    (spectralGraphEmbedding_injective_dot _ (oscillatorWeight_ge_one_dot d hd))

def Band (N : ℝ) (v : PhysicalH d) : Prop :=
  ∀ k, bargmann d v k ≠ 0 →
    N ≤ oscillatorWeightDot d k ∧ oscillatorWeightDot d k < 2*N

theorem embed_band (hd : 0 < d) {N : ℝ} (hN : 0 < N)
    (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v) :
    ‖embed hd ((synth d).symm v)‖ ≤ 1/N := by
  rw [embed_apply,synth_norm]
  exact oscillatorGraph_unitBand_inverse_dot d hd N hN ((synth d).symm v)
    ((synth_symm_norm v).le.trans hv) hband

def Symmetric (hd : 0 < d) (T : FockH d →L[ℝ] PhysicalH d) : Prop :=
  ∀ x y : FockH d, ⟪embed hd x,T y⟫ = ⟪T x,embed hd y⟫

theorem physical_real_inner (x y : PhysicalH d) :
    inner ℝ x y = (⟪x,y⟫ : ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x,y⟫ : ℂ).re + ‖y‖ ^ 2 at hc
  linarith only [hr,hc]

theorem Symmetric.real {hd : 0 < d} {T : FockH d →L[ℝ] PhysicalH d} (h : Symmetric hd T) :
    GraphSymmetricDot (embed hd) T := by
  intro x y
  rw [physical_real_inner,physical_real_inner,h x y]

theorem synth_symmetric (hd : 0 < d) : Symmetric hd (synth d).toContinuousLinearMap := by
  intro x y
  change ⟪embed hd x,synth d y⟫ = ⟪synth d x,embed hd y⟫
  rw [embed_apply,embed_apply,synth_inner,synth_inner]
  exact spectralGraphEmbedding_symmetric_dot _ (oscillatorWeight_ge_one_dot d hd) x y

variable {b : (Fin d → ℕ) → ℝ}

def Elliptic.domain (h : Elliptic b c C) : FockH d ≃L[ℝ] PhysicalH d :=
  (h.equiv.restrictScalars ℝ).trans (synth d)

theorem Elliptic.symmetric (h : Elliptic b c C) (hd : 0 < d) :
    Symmetric hd h.domain.toContinuousLinearMap := by
  intro x y
  change ⟪embed hd x,synth d (h.forward.operator y)⟫ =
    ⟪synth d (h.forward.operator x),embed hd y⟫
  rw [embed_apply,embed_apply,synth_inner,synth_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  funext k
  simp only [RCLike.inner_apply,oscillatorGraphEmbeddingDot,spectralGraphEmbedding_apply_dot,
    Diagonal.apply,map_mul,map_inv₀,Complex.conj_ofReal]
  ring

#print axioms embed_band
#print axioms Elliptic.symmetric
end Flandrin.Graph
