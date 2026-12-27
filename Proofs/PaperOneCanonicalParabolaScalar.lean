module
public import SharpQuadratic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# Canonical scalar parabolic cut from the actual positive-semidefinite bound

This module belongs to the separate quadrics import tree. It uses the
already proved actual PSD operator bound in signal dimension one, not a
new general convex-set estimate. It identifies the literal scalar
Schwartz wave and complex-plane angular Wigner integral with the Fin 1
product measures and the matrix cut Q=diag(a,0), l=(b,-1), offset c.

The scalar integrability hypothesis is the natural Wigner integral
domain of that PSD theorem. For actual Schwartz waves it is precisely
the integrability proved by the existing planar Wigner sources (the
literal angular integrand is identified below). The planar and quad
module trees remain separate; no colliding module imports or hidden
replacement of the general Theorem 3.1 boundedness gap is attempted.
-/
noncomputable section
namespace Flandrin
open MeasureTheory Complex Real Matrix Set Filter
open scoped Matrix ComplexInnerProductSpace ComplexConjugate SchwartzMap ENNReal

def scalarQuadEvalDot : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

theorem scalarQuadEval_mp_dot :
    MeasurePreserving scalarQuadEvalDot (volume : Measure (Fin 1 → ℝ))
      (volume : Measure ℝ) :=
  volume_preserving_piUnique (fun _ : Fin 1 => ℝ)

def scalarQuadLiftDot (u : 𝓢(ℝ,ℂ)) : PhysicalH 1 :=
  Lp.compMeasurePreserving scalarQuadEvalDot scalarQuadEval_mp_dot
    (u.toLp 2 (volume : Measure ℝ))

theorem scalarQuadLift_norm_dot (u : 𝓢(ℝ,ℂ)) :
    ‖scalarQuadLiftDot u‖ = ‖u.toLp 2 (volume : Measure ℝ)‖ :=
  Lp.norm_compMeasurePreserving _ scalarQuadEval_mp_dot

theorem scalarQuadLift_ae_dot (u : 𝓢(ℝ,ℂ)) :
    scalarQuadLiftDot u =ᵐ[volume] (fun x : Fin 1 → ℝ => u (x 0)) := by
  have he := Lp.coeFn_compMeasurePreserving
    (u.toLp 2 (volume : Measure ℝ)) scalarQuadEval_mp_dot
  have hu := scalarQuadEval_mp_dot.quasiMeasurePreserving.ae_eq_comp
    (u.coeFn_toLp (p:=2) (by norm_num) (volume : Measure ℝ))
  exact he.trans hu

/-- Evaluation of the one phase coordinate carries product phase
Lebesgue measure to actual planar Lebesgue measure, without a factor. -/
def scalarQuadPhaseDot : PhaseX 1 ≃ᵐ ℂ :=
  (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).trans
    Complex.measurableEquivRealProd.symm

theorem scalarQuadPhase_mp_dot :
    MeasurePreserving scalarQuadPhaseDot (phaseVolume 1) (volume : Measure ℂ) :=
  (Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd).comp
    (measurePreserving_funUnique ((volume : Measure ℝ).prod volume) (Fin 1))

/-- The scalar Wigner evaluation of the actual lifted physical vectors,
via the already proved representative-invariant multidimensional
formula and the genuine finite tensor product identity. -/
theorem scalarQuadLift_wigner_dot (u v : 𝓢(ℝ,ℂ)) (x : PhaseX 1) :
    wignerPhase (scalarQuadLiftDot u) (scalarQuadLiftDot v) x =
      wigner1 u v (scalarQuadPhaseDot x).re (scalarQuadPhaseDot x).im := by
  let F := scalarQuadLiftDot u
  let G := scalarQuadLiftDot v
  let f : (Fin 1→ℝ) → ℂ := fun y => u (y 0)
  let g : (Fin 1→ℝ) → ℂ := fun y => v (y 0)
  have hF : F =ᵐ[volume] f := scalarQuadLift_ae_dot u
  have hG : G =ᵐ[volume] g := scalarQuadLift_ae_dot v
  have hf : f = packetTensor (fun _ : Fin 1 => (u : ℝ→ℂ)) := by
    funext y
    simp [f,packetTensor,Fin.prod_univ_one]
  have hg : g = packetTensor (fun _ : Fin 1 => (v : ℝ→ℂ)) := by
    funext y
    simp [g,packetTensor,Fin.prod_univ_one]
  change wignerN F G (qCoord x) (pCoord x) = _
  calc
    _ = ((Real.pi:ℂ)⁻¹)^1 * ⟪phaseReflect (qCoord x) (pCoord x) G,F⟫ :=
      wigner_hilbert F G F G EventuallyEq.rfl EventuallyEq.rfl (qCoord x) (pCoord x)
    _ = wignerN f g (qCoord x) (pCoord x) :=
      (wigner_hilbert f g F G hF hG (qCoord x) (pCoord x)).symm
    _ = _ := by
      rw [hf,hg,wignerN_product,Fin.prod_univ_one]
      rfl

/-- Direct printed angular integrand of the scalar h=1 physical Wigner
formula used in the other (planar) module tree. No convention mismatch. -/
theorem quadWigner1_angular_formula_dot (u v : ℝ→ℂ) (q p : ℝ) :
    wigner1 u v q p = (2*(Real.pi:ℂ)*1)⁻¹ *
      ∫ y : ℝ, Complex.exp (-((p*y/1 : ℝ) : ℂ) * Complex.I) *
        u (q+y/2) * conj (v (q-y/2)) := by
  unfold wigner1
  simp only [one_div,mul_one,div_one]
  have he (y : ℝ) : -(Complex.I*(y:ℂ)*(p:ℂ)) =
      -((p*y:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [he]

def canonicalParabolaQDot (a : ℝ) : Matrix (JIx 1) (JIx 1) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin 1 => a) (fun _ : Fin 1 => 0))

def canonicalParabolaLDot (b : ℝ) : JIx 1 → ℝ :=
  Sum.elim (fun _ : Fin 1 => b) (fun _ : Fin 1 => -1)

theorem canonicalParabolaQ_psd_dot {a : ℝ} (ha : 0 ≤ a) :
    (canonicalParabolaQDot a).PosSemidef := by
  rw [canonicalParabolaQDot,posSemidef_diagonal_iff]
  intro i
  cases i <;> simp [ha]

theorem canonicalParabola_energy_dot (a b c : ℝ) (x : PhaseX 1) :
    affineEnergy (canonicalParabolaQDot a) (canonicalParabolaLDot b) c x =
      a*(x 0).1^2+b*(x 0).1+c-(x 0).2 := by
  simp only [affineEnergy,qdot,canonicalParabolaQDot,canonicalParabolaLDot,
    dotProduct,Matrix.mulVec_diagonal,Fintype.sum_sum_type,Fin.sum_univ_one,
    show splitP 1 x (Sum.inl 0) = (x 0).1 from rfl,
    show splitP 1 x (Sum.inr 0) = (x 0).2 from rfl,Sum.elim_inl,Sum.elim_inr]
  ring

theorem canonicalParabola_cut_preimage_dot (a b c : ℝ) :
    scalarQuadPhaseDot ⁻¹' {z : ℂ | a*z.re^2+b*z.re+c ≤ z.im} =
      {x : PhaseX 1 | affineEnergy (canonicalParabolaQDot a)
        (canonicalParabolaLDot b) c x ≤ 0} := by
  ext x
  change (a*(x 0).1^2+b*(x 0).1+c≤(x 0).2) ↔
    affineEnergy (canonicalParabolaQDot a) (canonicalParabolaLDot b) c x ≤ 0
  rw [canonicalParabola_energy_dot,sub_nonpos]

/-- Bound one for the actual scalar canonical parabolic epigraph,
from the existing dimension-one PSD affine quadratic cut. It holds
for every actual integrable scalar Wigner pair, hence in particular
on Schwartz tests by their physical Wigner integrability. -/
theorem canonicalParabola_scalar_bound_dot {a : ℝ} (ha : 0 ≤ a)
    (b c : ℝ) (u v : 𝓢(ℝ,ℂ))
    (hI : Integrable (fun z : ℂ => wigner1 u v z.re z.im)) :
    ‖∫ z in {z : ℂ | a*z.re^2+b*z.re+c ≤ z.im}, wigner1 u v z.re z.im‖ ≤
      ‖v.toLp 2 (volume : Measure ℝ)‖ * ‖u.toLp 2 (volume : Measure ℝ)‖ := by
  let F := scalarQuadLiftDot u
  let G := scalarQuadLiftDot v
  let K : Set ℂ := {z | a*z.re^2+b*z.re+c ≤ z.im}
  have hW : Integrable (wignerPhase F G) (phaseVolume 1) :=
    (scalarQuadPhase_mp_dot.integrable_comp_of_integrable hI).congr
      (Eventually.of_forall fun x => (scalarQuadLift_wigner_dot u v x).symm)
  have hP := scalarQuadPhase_mp_dot.setIntegral_preimage_emb
    scalarQuadPhaseDot.measurableEmbedding (fun z => wigner1 u v z.re z.im) K
  have hEq : (∫ z in K,wigner1 u v z.re z.im) =
      ∫ x in {x | affineEnergy (canonicalParabolaQDot a)
        (canonicalParabolaLDot b) c x ≤ 0}, wignerPhase F G x ∂phaseVolume 1 := by
    rw [← hP]
    change (∫ x in scalarQuadPhaseDot ⁻¹' K,
      wigner1 u v (scalarQuadPhaseDot x).re (scalarQuadPhaseDot x).im ∂phaseVolume 1) = _
    rw [show K = {z : ℂ | a*z.re^2+b*z.re+c ≤ z.im} by rfl,
      canonicalParabola_cut_preimage_dot]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (scalarQuadLift_wigner_dot u v x).symm
  rw [show ({z : ℂ | a*z.re^2+b*z.re+c ≤ z.im}:Set ℂ) = K by rfl,hEq]
  rw [← scalarQuadLift_norm_dot v,← scalarQuadLift_norm_dot u]
  exact
    (psd_wigner_bound (d:=0) (canonicalParabolaQDot a)
      (canonicalParabolaQ_psd_dot ha) (canonicalParabolaLDot b) c F G hW)

#print axioms scalarQuadEval_mp_dot
#print axioms scalarQuadLift_norm_dot
#print axioms scalarQuadLift_ae_dot
#print axioms scalarQuadPhase_mp_dot
#print axioms scalarQuadLift_wigner_dot
#print axioms quadWigner1_angular_formula_dot
#print axioms canonicalParabolaQ_psd_dot
#print axioms canonicalParabola_energy_dot
#print axioms canonicalParabola_cut_preimage_dot
#print axioms canonicalParabola_scalar_bound_dot
end Flandrin
