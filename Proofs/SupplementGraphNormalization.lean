module
public import SupplementGraphMoyal

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
open FixedCount.Oscillator

theorem element_zero : element (0 : Mat d) =
    matrixElement (LinearIsometryEquiv.refl ℂ (PhysicalH d)) := by
  have hU (F : PhysicalH d) : supplementAxisUnitaryDot 0 F = F := by
    apply (bargmann d).injective
    ext k
    rw [supplementAxisUnitary_apply_dot,supplementAxisNormalizedOp_coord_dot]
    simp [supplementAxisPhaseDot]
  have he (F : PhysicalH d) : operator 0 F = F := by
    have h := hU F
    rw [supplementAxisUnitary_apply_dot,supplementAxisNormalizedOpDot] at h
    simpa [supplementAxisNormScalarDot,FunLike.coe_smul] using h
  funext z w
  rw [element,←(phase_split d).integral_comp
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  have h := radial_packet (0 : Fin d → ℝ) z w 1 1
  rw [one_smul,one_smul,he] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  simp [phaseFactor,qdot,wave_eq,radialSymbol,quadraticWindow]
  rfl

theorem cayley_jacobian (L : Mat d) (hi : IsUnit (1-paperJ d * L).det) :
    (-(1 + cayley L)).det⁻¹ =
      (1-paperJ d * L).det * (-(1+1:Mat d)).det⁻¹ := by
  have he : (1-paperJ d * L) * (-(1+cayley L)) = -(1+1) := by
    rw [Matrix.mul_neg,Matrix.mul_add,Matrix.mul_one,cayley,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
    abel
  rw [←he,Matrix.det_mul,mul_inv_rev,←mul_assoc,mul_comm _ (_⁻¹),inv_mul_cancel_left₀ hi.ne_zero]

theorem base_det (d : ℕ) : (-(1+1 : Mat d)).det ≠ 0 := by
  rw [show -(1+1:Mat d) = (-2:ℝ) • (1:Mat d) by rw [neg_smul,two_smul],Matrix.det_smul,
    Matrix.det_one]
  norm_num

theorem mass_relation (U : Lift d) (S : Mat d) (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hu : Covers U S⁻¹) (hd : (-(1+S)).det ≠ 0) {c : ℝ}
    (hm : ∀ F : PhysicalH d, (∫ s : Phase d, ‖⟪coherent s,F⟫‖^2) = c * ‖F‖^2) :
    mass (matrixElement U) = |(-(1+S)).det⁻¹| * (c * ‖packetLp (0 : Params d)‖^2) := by
  unfold mass
  simp_rw [opposite_norm hs hu]
  rw [matrix_change _ hd (fun s => ‖⟪coherent s,U (packetLp 0)⟫‖^2)
    (((coherent_cont d).inner continuous_const).norm.pow _),hm,U.norm_map]


theorem scalar_norm {L : Mat d} (hl : L.IsSymm) (hi : IsUnit (1 - paperJ d * L).det)
    {U : Lift d} (hu : Covers U (cayley L)⁻¹) {z : ℂ}
    (he : ∀ v w, element L v w = z * matrixElement U v w) :
    ‖(Real.sqrt |(1 + paperJ d * L).det|:ℂ) * z‖ = 1 := by
  obtain ⟨c,hc,hm⟩ := coherent_moyal d
  have hn (s : Phase d) : coherentElement (element L) s (-s) =
      z * coherentElement (matrixElement U) s (-s) := by
    rw [coherentElement,coherentElement,he,mul_left_comm]
  have hm' : mass (element L) = ‖z‖^2 * mass (matrixElement U) := by
    unfold mass
    simp_rw [hn,norm_mul,mul_pow,integral_const_mul]
  have hd : (-(1+cayley L)).det ≠ 0 := by
    intro hn
    have hh := cayley_jacobian L hi
    rw [hn,inv_zero] at hh
    exact mul_ne_zero hi.ne_zero (inv_ne_zero (base_det d)) hh.symm
  let V := LinearIsometryEquiv.refl ℂ (PhysicalH d)
  have hV : Covers V (1 : Mat d)⁻¹ := by
    intro v w s
    simp [V]
  have h₁ := mass_relation V 1 (Matrix.symplecticGroup _ _).one_mem hV (base_det d) hm
  have h₂ := mass_relation U (cayley L) (cayley_symplectic hl hi) hu hd hm
  rw [element_mass,element_zero,h₁,h₂,cayley_jacobian L hi,abs_mul] at hm'
  have hf : 0 < |(-(1+1:Mat d)).det⁻¹| * (c * ‖packetLp (0 : Params d)‖^2) :=
    mul_pos (abs_pos.mpr (inv_ne_zero (base_det d)))
      (mul_pos hc (pow_pos (norm_pos_iff.mpr (vacuum_ne d)) _))
  have hv : ‖z‖^2 * |(1-paperJ d * L).det| = 1 := by
    apply mul_right_cancel₀ hf.ne'
    rw [one_mul]
    conv => rhs; rw [hm']
    ring
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),←cayley_det_sign hl]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (abs_nonneg _),mul_comm,hv,one_pow]

#print axioms scalar_norm
end Flandrin.Graph
