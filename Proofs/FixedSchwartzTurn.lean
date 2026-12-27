module
public import FixedSchwartzOperator

@[expose] public section

/-! Identification of the physical quarter turn with the normalized
inverse Fourier integral, by agreement on a Schwartz-dense packet family.
The inverse quarter turn is its third power. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter WignerPaperIFixedPacket Matrix Set
open scoped SchwartzMap FourierTransform

variable {d : ℕ}

def angularScale (d : ℕ) : REuclidean d ≃L[ℝ] REuclidean d :=
  ({ toFun := fun x => physicalScale • x
     invFun := fun x => physicalScale⁻¹ • x
     left_inv := fun x => inv_smul_smul₀ physicalScale_ne_zero x
     right_inv := fun x => smul_inv_smul₀ physicalScale_ne_zero x
     map_add' := fun x y => smul_add physicalScale x y
     map_smul' := fun a x => smul_comm physicalScale a x } :
      REuclidean d ≃ₗ[ℝ] REuclidean d).toContinuousLinearEquiv

def turnConstant : ℂ := ((Real.pi:ℂ) / -(-(1/2:ℂ))) ^ (1/2:ℂ)

theorem turnConstant_ne_zero : turnConstant ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

theorem turnGaussian (z : ℂ) (x : ℝ) :
    (∫ y : ℝ, exp (I * y * x) * hermitePacket z y) =
      turnConstant * hermitePacket (I*z) x := by
  have he (y : ℝ) : exp (I * y * x) * hermitePacket z y =
      exp ((-(1/2:ℂ)) * (y:ℂ)^2 + (2*z+I*x)*y + -(z^2)) := by
    rw [hermitePacket,← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic (by norm_num : (-(1/2:ℂ)).re<0),turnConstant,hermitePacket]
  congr 2
  ring_nf
  simp [I_sq]
  ring

def turnSchwartz (d : ℕ) : 𝓢(Vec d,ℂ) →L[ℂ] 𝓢(Vec d,ℂ) :=
  (turnConstant^d)⁻¹ • ((pullFromEuclidean d).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (angularScale d)).comp
      ((FourierTransform.fourierInvCLM ℂ 𝓢(REuclidean d,ℂ)).comp (liftFromCoordinates d))))

private theorem turn_character (x y : Vec d) :
    ↑(2 * Real.pi * inner ℝ (WithLp.toLp 2 y)
      (physicalScale • WithLp.toLp 2 x)) * I = ∑ i, I * y i * x i := by
  rw [real_inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    WithLp.ofLp_toLp,WithLp.ofLp_toLp,physicalScale,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
  simp only [dotProduct,ofReal_sum,ofReal_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem turnSchwartz_integral (f : 𝓢(Vec d,ℂ)) (x : Vec d) :
    turnSchwartz d f x =
      (turnConstant^d)⁻¹ * ∫ y : Vec d, exp (∑ i, I * y i * x i) * f y := by
  change (turnConstant^d)⁻¹ * 𝓕⁻ (liftFromCoordinates d f)
    (physicalScale • WithLp.toLp 2 x) = _
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding]
  apply congrArg (fun z : ℂ => (turnConstant^d)⁻¹ * z)
  apply integral_congr_ae
  filter_upwards with y
  rw [turn_character]
  rfl

theorem turnSchwartz_packet (u : Fin d → ℂ) (x : Vec d) :
    turnSchwartz d (normalizedPacket d u) x =
      gaussianNorm d * packetVec (turnParam (hermiteParam u)) x := by
  let F (i : Fin d) (y : ℝ) := exp (I * y * x i) * hermitePacket (hermiteParam u i) y
  have he (y : Vec d) : exp (∑ i, I * y i * x i) * normalizedPacket d u y =
      gaussianNorm d * ∏ i, F i (y i) := by
    rw [normalizedPacket_vec,exp_sum,mul_left_comm]
    exact congrArg (gaussianNorm d * ·) (Finset.prod_mul_distrib.symm)
  rw [turnSchwartz_integral]
  simp_rw [he]
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod F]
  unfold F
  simp_rw [turnGaussian]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_left_comm,inv_mul_cancel_left₀ (pow_ne_zero _ turnConstant_ne_zero)]
  rfl


theorem turnSchwartz_L2 (f : 𝓢(Vec d,ℂ)) :
    (turnSchwartz d f).toLp 2 volume = quarterTurn d (f.toLp 2 volume) := by
  let e : 𝓢(Vec d,ℂ) →L[ℂ] PhysicalH d := SchwartzMap.toLpCLM ℂ ℂ 2 volume
  let U := (quarterTurn d).toLinearIsometry.toContinuousLinearMap
  have he : e.comp (turnSchwartz d) = U.comp e := by
    apply ContinuousLinearMap.ext_on (normalizedPacket_dense d)
    rintro _ ⟨u,rfl⟩
    change (turnSchwartz d (normalizedPacket d u)).toLp 2 volume =
      quarterTurn d ((normalizedPacket d u).toLp 2 volume)
    rw [normalizedPacket_L2,map_smul,quarterTurn_packet]
    apply Lp.ext
    filter_upwards [(turnSchwartz d (normalizedPacket d u)).coeFn_toLp (p:=2) two_ne_zero volume,
      Lp.coeFn_smul (gaussianNorm d) (packetLp (turnParam (hermiteParam u))),
      packetLp_ae (turnParam (hermiteParam u))] with x h1 h2 h3
    rw [h1,h2,Pi.smul_apply,h3,smul_eq_mul,turnSchwartz_packet]
  exact DFunLike.congr_fun he f

theorem IsSchwartzWave.quarterTurn {F : PhysicalH d} (h : IsSchwartzWave F) :
    IsSchwartzWave (Flandrin.quarterTurn d F) := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨turnSchwartz d f,turnSchwartz_L2 f⟩

theorem IsSchwartzWave.quarterTurn_symm {F : PhysicalH d} (h : IsSchwartzWave F) :
    IsSchwartzWave ((Flandrin.quarterTurn d).symm F) := by
  let U := Flandrin.quarterTurn d
  have he : U.symm F = U (U (U F)) := by
    apply U.injective
    rw [U.apply_symm_apply]
    exact (turn_four F).symm
  rw [he]
  exact h.quarterTurn.quarterTurn.quarterTurn

#print axioms turnSchwartz_L2
#print axioms IsSchwartzWave.quarterTurn
#print axioms IsSchwartzWave.quarterTurn_symm
end Flandrin.FixedCount

