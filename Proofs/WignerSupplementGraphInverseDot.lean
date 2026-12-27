module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Inverse derivative and energy-band inverse-vector estimates from
Supplement (5.2), with the common graph domain treated as a Banach space.
The real scalar field is intentional: the physical complex Hilbert
space can be restricted to its underlying real Hilbert norm and inner
product, since all inverse bounds concern real norms.

No boundedness of the unbounded symmetric quadratic on H is presumed.
The input is a bounded map D→H and a genuine continuous linear
equivalence D≃H, where D carries the common oscillator graph norm. -/

open scoped InnerProductSpace

namespace Wigner.SupplementPV

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Exact derivative of inversion for a curve of graph-domain
equivalences. Mathlib's inversion is smooth locally at every genuine
equivalence; the differentiated identity fixes the derivative. -/
theorem graph_inverse_derivative_dot
    (B : ℝ → D ≃L[ℝ] H) (t : ℝ) (DB : D →L[ℝ] H)
    (hb : HasDerivAt (fun s => (B s : D →L[ℝ] H)) DB t) :
    HasDerivAt (fun s => ((B s).symm : H →L[ℝ] D))
      (-((B t).symm : H→L[ℝ] D).comp (DB.comp ((B t).symm : H→L[ℝ] D))) t := by
  let invB : ℝ → H→L[ℝ] D := fun s => (B s).symm
  have he : invB = fun s => ContinuousLinearMap.inverse (B s : D→L[ℝ] H) := by
    funext s
    exact (ContinuousLinearMap.inverse_equiv (B s)).symm
  have hinvDiff : DifferentiableAt ℝ invB t := by
    rw [he]
    have hd := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (B t)).differentiableAt
      (by norm_num)
    exact hd.comp t hb.differentiableAt
  let di : H→L[ℝ] D := deriv invB t
  have hdi : HasDerivAt invB di t := hinvDiff.hasDerivAt
  have hprod := hb.clm_comp hdi
  have hprodconst :
      (fun s => (B s : D→L[ℝ] H).comp (invB s)) = fun _ : ℝ => ContinuousLinearMap.id ℝ H := by
    funext s
    ext v
    simp [invB]
  rw [hprodconst] at hprod
  have hzero : DB.comp (invB t) + (B t : D→L[ℝ] H).comp di = 0 :=
    hprod.unique (hasDerivAt_const t (ContinuousLinearMap.id ℝ H))
  have hdi_eq : di = -((B t).symm : H→L[ℝ] D).comp (DB.comp (invB t)) := by
    ext v
    apply (B t).injective
    have hv := congrArg (fun L : H→L[ℝ] H => L v) hzero
    change DB (invB t v) + B t (di v) = 0 at hv
    change B t (di v) = B t (-((B t).symm (DB (invB t v))))
    rw [map_neg,ContinuousLinearEquiv.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_right hv
  rw [hdi_eq] at hdi
  exact hdi

/-- Symmetric operator B on the actual embedded common domain. -/
def GraphSymmetricDot (J : D→L[ℝ] H) (B : D→L[ℝ] H) : Prop :=
  ∀ x y : D, ⟪J x,B y⟫_ℝ = ⟪B x,J y⟫_ℝ

omit [CompleteSpace D] [CompleteSpace H] in
/-- The inverse, viewed as H→H through the embedding, is genuinely
symmetric. This uses two arbitrary inverse images in D. -/
theorem graph_inverse_symmetry_dot (J : D→L[ℝ] H) (B : D≃L[ℝ] H)
    (hB : GraphSymmetricDot J (B : D→L[ℝ] H)) (u v : H) :
    ⟪u,J (B.symm v)⟫_ℝ = ⟪J (B.symm u),v⟫_ℝ := by
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
    using (hB (B.symm u) (B.symm v)).symm

omit [CompleteSpace D] in
/-- B⁻¹T on D extends to H by adjunction of the bounded T B⁻¹.
This supplies the reverse order in (5.2) without treating T as bounded
on H. T may be the oscillator H or the derivative B'. -/
theorem graph_inverse_reverse_product_dot (J : D→L[ℝ] H)
    (B : D≃L[ℝ] H) (T : D→L[ℝ] H)
    (hB : GraphSymmetricDot J (B : D→L[ℝ] H)) (hT : GraphSymmetricDot J T)
    (x : D) :
    J (B.symm (T x)) =
      ContinuousLinearMap.adjoint (T.comp (B.symm : H→L[ℝ] D)) (J x) := by
  apply ext_inner_left ℝ
  intro y
  calc
    _ = ⟪J (B.symm y),T x⟫_ℝ := graph_inverse_symmetry_dot J B hB y (T x)
    _ = ⟪T (B.symm y),J x⟫_ℝ := hT (B.symm y) x
    _ = _ := ((T.comp (B.symm : H→L[ℝ] D)).adjoint_inner_right y (J x)).symm

omit [CompleteSpace D] in
/-- Quantitative adjoint bound for the reverse product. -/
theorem graph_inverse_reverse_norm_dot (J : D→L[ℝ] H)
    (B : D≃L[ℝ] H) (T : D→L[ℝ] H)
    (hB : GraphSymmetricDot J (B : D→L[ℝ] H)) (hT : GraphSymmetricDot J T)
    (K : ℝ) (hK : ‖T.comp (B.symm : H→L[ℝ] D)‖ ≤ K) (x : D) :
    ‖J (B.symm (T x))‖ ≤ K*‖J x‖ := by
  rw [graph_inverse_reverse_product_dot J B T hB hT x]
  calc
    _ ≤ ‖ContinuousLinearMap.adjoint (T.comp (B.symm : H→L[ℝ] D))‖ * ‖J x‖ :=
      (ContinuousLinearMap.adjoint (T.comp (B.symm : H→L[ℝ] D))).le_opNorm _
    _ = ‖T.comp (B.symm : H→L[ℝ] D)‖ * ‖J x‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

omit [CompleteSpace D] in
/-- Move the inverse onto the fixed unit input band vector. The spectral
band only supplies the oscillator inverse-vector bound ‖J H⁻¹ v‖≤1/N.
No statement about the energy of the evolved vector is used. -/
theorem energy_band_inverse_vector_dot (J : D→L[ℝ] H)
    (B H₀ : D≃L[ℝ] H)
    (hB : GraphSymmetricDot J (B : D→L[ℝ] H))
    (hH : GraphSymmetricDot J (H₀ : D→L[ℝ] H))
    (N K : ℝ) (_hN : 0 < N)
    (hK : ‖(H₀ : D→L[ℝ] H).comp (B.symm : H→L[ℝ] D)‖ ≤ K)
    (v : H) (hv : ‖J (H₀.symm v)‖ ≤ 1/N) :
    ‖J (B.symm v)‖ ≤ K/N := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have h := graph_inverse_reverse_norm_dot J B (H₀ : D→L[ℝ] H) hB hH K hK (H₀.symm v)
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at h
  calc
    _ ≤ K*‖J (H₀.symm v)‖ := h
    _ ≤ K*(1/N) := mul_le_mul_of_nonneg_left hv hK₀
    _ = _ := by ring

/-- True bound on the derivative of the moving inverse test vector.
The bounded product B'B⁻¹ gives its reverse adjoint, which is multiplied
by the already controlled B⁻¹v. This is the manuscript's K/N estimate. -/
theorem energy_band_inverse_derivative_dot
    (J : D→L[ℝ] H) (B : ℝ→D≃L[ℝ] H) (H₀ : D≃L[ℝ] H)
    (t : ℝ) (DB : D→L[ℝ] H)
    (hb : HasDerivAt (fun s => (B s : D→L[ℝ] H)) DB t)
    (hB : GraphSymmetricDot J (B t : D→L[ℝ] H))
    (hDB : GraphSymmetricDot J DB)
    (hH : GraphSymmetricDot J (H₀ : D→L[ℝ] H))
    (N K K' : ℝ) (hN : 0 < N)
    (hK : ‖(H₀ : D→L[ℝ] H).comp ((B t).symm : H→L[ℝ] D)‖ ≤ K)
    (hK' : ‖DB.comp ((B t).symm : H→L[ℝ] D)‖ ≤ K')
    (v : H) (hv : ‖J (H₀.symm v)‖ ≤ 1/N) :
    ∃ z' : H, HasDerivAt (fun s => J ((B s).symm v)) z' t ∧
      ‖z'‖ ≤ K'*K/N := by
  let z' : H := J (-((B t).symm (DB ((B t).symm v))))
  refine ⟨z',?_,?_⟩
  · have hi := graph_inverse_derivative_dot B t DB hb
    have hvd := hi.clm_apply (hasDerivAt_const t v)
    have hj := J.hasFDerivAt.comp_hasDerivAt t hvd
    simpa [z',Function.comp_def] using hj
  · have h₁ := graph_inverse_reverse_norm_dot J (B t) DB hB hDB K' hK' ((B t).symm v)
    have h₂ := energy_band_inverse_vector_dot J (B t) H₀ hB hH N K hN hK v hv
    have hK'₀ : 0 ≤ K' := (norm_nonneg _).trans hK'
    dsimp [z']
    rw [map_neg,norm_neg]
    calc
      _ ≤ K'*‖J ((B t).symm v)‖ := h₁
      _ ≤ K'*(K/N) := mul_le_mul_of_nonneg_left h₂ hK'₀
      _ = _ := by ring

#print axioms graph_inverse_derivative_dot
#print axioms graph_inverse_symmetry_dot
#print axioms graph_inverse_reverse_product_dot
#print axioms graph_inverse_reverse_norm_dot
#print axioms energy_band_inverse_vector_dot
#print axioms energy_band_inverse_derivative_dot

end Wigner.SupplementPV

