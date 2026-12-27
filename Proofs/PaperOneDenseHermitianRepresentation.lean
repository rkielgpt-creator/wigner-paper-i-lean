module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Dense Schwartz Hermitian form representation, conditional on a uniform bound

Auxiliary mathematical bridge for the bounded self-adjoint epigraph
representative cited in Paper I Theorem 3.1. The bound is an explicit
hypothesis on the diagonal of the genuine test form in the Hilbert
norm. Complex polarization promotes it to a full paired
bound. `LinearMap.extendOfNorm` and the Hilbert-space Riesz equivalence
then construct the unique bounded self-adjoint representing operator.
The factor 4 is harmless: only existence of a bounded representative is
needed in the manuscript; no sharp norm claim is made.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Form" => D →ₗ[ℂ] D →ₗ⋆[ℂ] ℂ
local notation "⟪" x "," y "⟫" => inner ℂ x y

/-- First-linear, second-conjugate-linear complex polarization. -/
theorem firstLinear_form_polarization_dot (B : Form) (u v : D) :
    4 * B u v = B (u+v) (u+v) - B (u-v) (u-v) +
      Complex.I * (B (u+Complex.I • v) (u+Complex.I • v) -
        B (u-Complex.I • v) (u-Complex.I • v)) := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,
    Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [CompleteSpace H] in
/-- Direct finite estimate after simultaneous normalization of both tests. -/
theorem firstLinear_form_unit_bound_dot (j : D →ₗ[ℂ] H) (B : Form)
    (C : ℝ) (hC : 0 ≤ C)
    (hQ : ∀ u, ‖B u u‖ ≤ C * ‖j u‖^2) (u v : D)
    (hu : ‖j u‖ = 1) (hv : ‖j v‖ = 1) : ‖B u v‖ ≤ 4*C := by
  have hb (x : D) (hx : ‖j x‖ ≤ 2) : ‖B x x‖ ≤ 4*C := by
    calc
      _ ≤ C * ‖j x‖^2 := hQ x
      _ ≤ C * 2^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx 2) hC
      _ = _ := by ring
  have h1 : ‖j (u+v)‖ ≤ 2 := by
    rw [map_add]
    exact (norm_add_le _ _).trans_eq (by rw [hu,hv];norm_num)
  have h2 : ‖j (u-v)‖ ≤ 2 := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [hu,hv];norm_num)
  have hi : ‖j (Complex.I • v)‖ = 1 := by
    rw [map_smul,norm_smul,Complex.norm_I,hv,one_mul]
  have h3 : ‖j (u+Complex.I • v)‖ ≤ 2 := by
    rw [map_add]
    exact (norm_add_le _ _).trans_eq (by rw [hu,hi];norm_num)
  have h4 : ‖j (u-Complex.I • v)‖ ≤ 2 := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [hu,hi];norm_num)
  let q₁ := B (u+v) (u+v)
  let q₂ := B (u-v) (u-v)
  let q₃ := B (u+Complex.I • v) (u+Complex.I • v)
  let q₄ := B (u-Complex.I • v) (u-Complex.I • v)
  have hpol : 4 * B u v = q₁-q₂ + Complex.I*(q₃-q₄) :=
    firstLinear_form_polarization_dot B u v
  have hn₁ : ‖q₁‖ ≤ 4*C := hb _ h1
  have hn₂ : ‖q₂‖ ≤ 4*C := hb _ h2
  have hn₃ : ‖q₃‖ ≤ 4*C := hb _ h3
  have hn₄ : ‖q₄‖ ≤ 4*C := hb _ h4
  have hn : ‖4 * B u v‖ ≤ 16*C := by
    rw [hpol]
    calc
      _ ≤ ‖q₁-q₂‖ + ‖Complex.I*(q₃-q₄)‖ := norm_add_le _ _
      _ ≤ (‖q₁‖+‖q₂‖) + (‖q₃‖+‖q₄‖) := by
        rw [norm_mul,Complex.norm_I,one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 16*C := by linarith
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at hn
  linarith

omit [CompleteSpace H] in
/-- Full two-slot bound in the Hilbert norm; normalization is on the
actual dense image, not the stronger Schwartz topology. -/
theorem firstLinear_form_quadratic_to_bilinear_dot
    (j : D →ₗ[ℂ] H) (hj : Function.Injective j) (B : Form)
    (C : ℝ) (hC : 0 ≤ C) (hQ : ∀ u, ‖B u u‖ ≤ C * ‖j u‖^2) :
    ∀ u v, ‖B u v‖ ≤ (4*C)*‖j u‖*‖j v‖ := by
  intro u v
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hu : ‖j u‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h => hu0 (hj (by simpa using h)))
  have hv : ‖j v‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h => hv0 (hj (by simpa using h)))
  let a : ℂ := (‖j u‖ : ℂ)
  let b : ℂ := (‖j v‖ : ℂ)
  let u₀ := a⁻¹ • u
  let v₀ := b⁻¹ • v
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have na : ‖a‖ = ‖j u‖ := Complex.norm_of_nonneg (norm_nonneg _)
  have nb : ‖b‖ = ‖j v‖ := Complex.norm_of_nonneg (norm_nonneg _)
  have hun : ‖j u₀‖ = 1 := by
    rw [show u₀ = a⁻¹ • u by rfl,map_smul,norm_smul,norm_inv,na,inv_mul_cancel₀ hu]
  have hvn : ‖j v₀‖ = 1 := by
    rw [show v₀ = b⁻¹ • v by rfl,map_smul,norm_smul,norm_inv,nb,inv_mul_cancel₀ hv]
  have hU := firstLinear_form_unit_bound_dot j B C hC hQ u₀ v₀ hun hvn
  have hAu : a • u₀ = u := by
    change a • (a⁻¹ • u) = u
    rw [smul_smul,mul_inv_cancel₀ ha,one_smul]
  have hBv : b • v₀ = v := by
    change b • (b⁻¹ • v) = v
    rw [smul_smul,mul_inv_cancel₀ hb,one_smul]
  have hconj : conj b = b := Complex.conj_ofReal _
  have hEq : B u v = (a*b)*B u₀ v₀ := by
    calc
      B u v = B (a • u₀) (b • v₀) := by rw [hAu,hBv]
      _ = _ := by
        rw [map_smul B,LinearMap.smul_apply,map_smulₛₗ,hconj,smul_eq_mul,smul_eq_mul]
        ring
  rw [hEq,norm_mul,norm_mul,na,nb]
  calc
    _ ≤ (‖j u‖*‖j v‖)*(4*C) :=
      mul_le_mul_of_nonneg_left hU (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace H] in
/-- Dense test vectors separate points of the Hilbert space. -/
theorem dense_inner_separates_dot (j : D →ₗ[ℂ] H) (hd : DenseRange j)
    (x y : H) (h : ∀ v, ⟪j v,x⟫ = ⟪j v,y⟫) : x=y := by
  apply ext_inner_left ℂ
  intro z
  refine hd.induction ?_ (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) z
  rintro _ ⟨v,rfl⟩
  exact h v

/-- Taking the second slot fixed yields a linear (not conjugate-linear)
functional in the first variable. This makes the Riesz conjugation
orientation explicit. -/
def firstLinear_form_row_dot (B : Form) (u : D) : D →ₗ[ℂ] ℂ where
  toFun v := B v u
  map_add' x y := by simp
  map_smul' a v := by simp

/-- Construct the actual unique bounded selfadjoint representing map
from a full paired bound and genuine Hermitian symmetry. -/
theorem denseHermitian_representation_of_bilinear_bound_dot
    (j : D →ₗ[ℂ] H) (hd : DenseRange j) (B : Form)
    (hHerm : ∀ u v, B v u = conj (B u v))
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ u v, ‖B u v‖ ≤ C*‖j u‖*‖j v‖) :
    ∃! A : H →L[ℂ] H, IsSelfAdjoint A ∧ (∀ u v, B u v = ⟪j v,A (j u)⟫) := by
  let F (u : D) : H →L[ℂ] ℂ := (firstLinear_form_row_dot B u).extendOfNorm j
  have hFbound (u v : D) : ‖firstLinear_form_row_dot B u v‖ ≤
      (C*‖j u‖)*‖j v‖ := by
    change ‖B v u‖ ≤ _
    exact (hB v u).trans_eq (by ring)
  have hF (u v : D) : F u (j v) = B v u :=
    LinearMap.extendOfNorm_eq (f:=firstLinear_form_row_dot B u) (e:=j)
      hd ⟨C*‖j u‖,hFbound u⟩ v
  let Y (u : D) : H := (InnerProductSpace.toDual ℂ H).symm (F u)
  have hYpair (u v : D) : ⟪j v,Y u⟫ = B u v := by
    rw [← inner_conj_symm]
    change conj ⟪(InnerProductSpace.toDual ℂ H).symm (F u),j v⟫ = _
    rw [InnerProductSpace.toDual_symm_apply,hF,hHerm u v,Complex.conj_conj]
  have hYn (u : D) : ‖Y u‖ ≤ C*‖j u‖ := by
    change ‖(InnerProductSpace.toDual ℂ H).symm (F u)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le (f:=firstLinear_form_row_dot B u) (e:=j)
      hd (mul_nonneg hC (norm_nonneg _)) (hFbound u)
  let L : D →ₗ[ℂ] H :=
    { toFun := Y
      map_add' := by
        intro u w
        apply dense_inner_separates_dot j hd
        intro v
        rw [hYpair,inner_add_right,hYpair,hYpair,map_add,LinearMap.add_apply]
      map_smul' := by
        intro a u
        apply dense_inner_separates_dot j hd
        intro v
        change ⟪j v,Y (a • u)⟫ = ⟪j v,a • Y u⟫
        rw [hYpair,inner_smul_right,hYpair,map_smul,LinearMap.smul_apply,smul_eq_mul] }
  let A : H →L[ℂ] H := L.extendOfNorm j
  have hA (u : D) : A (j u) = Y u :=
    LinearMap.extendOfNorm_eq (f:=L) (e:=j) hd ⟨C,hYn⟩ u
  have hPair (u v : D) : B u v = ⟪j v,A (j u)⟫ := by
    rw [hA,hYpair]
  have hSym (u v : D) : ⟪A (j u),j v⟫ = ⟪j u,A (j v)⟫ := by
    calc
      _ = conj ⟪j v,A (j u)⟫ := (inner_conj_symm _ _).symm
      _ = conj (B u v) := by rw [← hPair u v]
      _ = B v u := (hHerm u v).symm
      _ = _ := hPair v u
  have hAll₁ (u : D) (y : H) : ⟪A (j u),y⟫ = ⟪j u,A y⟫ := by
    refine hd.induction ?_ (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner A.continuous)) y
    rintro _ ⟨v,rfl⟩
    exact hSym u v
  have hAll (x y : H) : ⟪A x,y⟫ = ⟪x,A y⟫ := by
    refine hd.induction ?_ (isClosed_eq (A.continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) x
    rintro _ ⟨u,rfl⟩
    exact hAll₁ u y
  have hSA : IsSelfAdjoint A :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hAll
  refine ⟨A,⟨hSA,hPair⟩,?_⟩
  intro G hG
  apply ContinuousLinearMap.ext
  intro x
  refine hd.induction ?_ (isClosed_eq G.continuous A.continuous) x
  rintro _ ⟨u,rfl⟩
  apply dense_inner_separates_dot j hd
  intro v
  rw [← hG.2 u v,← hPair u v]

/-- The exact form-bound-to-operator implication, with no additional
analytic assumption beyond the stated uniform quadratic estimate. -/
theorem denseHermitian_representation_of_quadratic_bound_dot
    (j : D →ₗ[ℂ] H) (hj : Function.Injective j) (hd : DenseRange j) (B : Form)
    (hHerm : ∀ u v, B v u = conj (B u v))
    (C : ℝ) (hC : 0 ≤ C) (hQ : ∀ u, ‖B u u‖ ≤ C*‖j u‖^2) :
    ∃! A : H →L[ℂ] H, IsSelfAdjoint A ∧ (∀ u v, B u v = ⟪j v,A (j u)⟫) :=
  denseHermitian_representation_of_bilinear_bound_dot j hd B hHerm (4*C)
    (mul_nonneg (by norm_num) hC)
    (firstLinear_form_quadratic_to_bilinear_dot j hj B C hC hQ)

#print axioms firstLinear_form_polarization_dot
#print axioms firstLinear_form_unit_bound_dot
#print axioms firstLinear_form_quadratic_to_bilinear_dot
#print axioms dense_inner_separates_dot
#print axioms denseHermitian_representation_of_bilinear_bound_dot
#print axioms denseHermitian_representation_of_quadratic_bound_dot
end Wigner.PaperOneSpectral
