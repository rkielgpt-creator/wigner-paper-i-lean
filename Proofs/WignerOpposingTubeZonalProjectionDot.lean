module
public import WignerOpposingTubeOrientationDot
public import WignerOpposingTubeDiskChordDot
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


/-! Actual S³ zonal kernel convolution. This proves the literal
orthogonality/projection algebra from Haar measure, not an abstract
hypothesis about a harmonic decomposition. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Real Metric Set Polynomial
open scoped InnerProductSpace ENNReal

abbrev TubeSphere := sphere (0:TubeE4) 1

def tubeSphereArea : Measure TubeSphere := (volume : Measure TubeE4).toSphere

instance : IsFiniteMeasure tubeSphereArea := by
  unfold tubeSphereArea
  infer_instance

def zonalPairPolynomial (m n : ℕ) (φ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval₂ MvPolynomial.C (MvPolynomial.X 0) *
  (Polynomial.Chebyshev.U ℝ (n:ℤ)).eval₂ MvPolynomial.C
    (MvPolynomial.C (cos φ)*MvPolynomial.X 0+
      MvPolynomial.C (sin φ)*MvPolynomial.X 1)

theorem zonalPairPolynomial_eval (m n : ℕ) (φ : ℝ) (z : ℂ) :
    tubePolyEval2 (zonalPairPolynomial m n φ) z =
      zonalU m z.re*zonalU n (z.re*cos φ+z.im*sin φ) := by
  unfold tubePolyEval2 zonalPairPolynomial zonalU
  rw [map_mul,Polynomial.hom_eval₂,Polynomial.hom_eval₂]
  have he : (MvPolynomial.eval (tubeCoord2 z)).comp MvPolynomial.C=RingHom.id ℝ := by
    ext x
    simp
  rw [he]
  simp [tubeCoord2, mul_comm]

theorem zonal_sphere_convolution_area (m n : ℕ) (x y : TubeSphere) :
    (∫ z : TubeSphere,zonalU m ⟪(x:TubeE4),(z:TubeE4)⟫_ℝ*
       zonalU n ⟪(z:TubeE4),(y:TubeE4)⟫_ℝ ∂tubeSphereArea)=
      if m=n then (2*π^2)*zonalU n ⟪(x:TubeE4),(y:TubeE4)⟫_ℝ/(n+1:ℝ) else 0 := by
  obtain ⟨L,φ,hφ,hx,hy,hxy⟩ := tube_two_unit_orientation (x:TubeE4) (y:TubeE4)
    (mem_sphere_zero_iff_norm.mp x.property) (mem_sphere_zero_iff_norm.mp y.property)
  let P := zonalPairPolynomial m n φ
  let F := fun z : TubeSphere => tubePolyEval2 P (z:TubeE4).fst
  have he (z : TubeSphere) :
      zonalU m ⟪(x:TubeE4),(z:TubeE4)⟫_ℝ*
        zonalU n ⟪(z:TubeE4),(y:TubeE4)⟫_ℝ =
      F (tubeSphereEquiv L z) := by
    rw [←L.inner_map_map (x:TubeE4) (z:TubeE4),
      ←L.inner_map_map (z:TubeE4) (y:TubeE4),hx,hy,
      real_inner_comm (cos φ • tubeE0+sin φ • tubeE1) (L (z:TubeE4)),
      inner_add_left]
    simp only [real_inner_smul_left,tubeE0_inner,tubeE1_inner]
    unfold F P
    change _=tubePolyEval2 (zonalPairPolynomial m n φ) (L (z:TubeE4)).fst
    rw [zonalPairPolynomial_eval]
    ring
  simp_rw [he]
  unfold tubeSphereArea
  rw [tubeSphere_integral_invariant L volume (LinearIsometryEquiv.measurePreserving L)]
  unfold F
  rw [sphere4_disk_polynomial]
  unfold P
  simp_rw [zonalPairPolynomial_eval]
  have hc := zonal_disk_integral_exact m n φ hφ
  rw [hxy]
  by_cases hm:m=n
  · rw [if_pos hm] at hc ⊢
    let I := ∫ z in ball (0:ℂ) 1,zonalU m z.re*zonalU n (z.re*cos φ+z.im*sin φ)
    change (1/π)*I=zonalU n (cos φ)/(n+1:ℝ) at hc
    change 2*π*I=(2*π^2)*zonalU n (cos φ)/(n+1:ℝ)
    calc
      _=(2*π^2)*((1/π)*I) := by field_simp [pi_ne_zero] <;> ring
      _=_ := by rw [hc]; ring
  · rw [if_neg hm] at hc ⊢
    have hzero : (∫ z in ball (0:ℂ) 1,zonalU m z.re*zonalU n (z.re*cos φ+z.im*sin φ))=0 :=
      (mul_eq_zero.mp hc).resolve_left (by positivity : (1/π:ℝ)≠0)
    simp [hzero]

theorem tubeSphereArea_real_mass : tubeSphereArea.real univ=2*π^2 := by
  let x : TubeSphere := ⟨tubeE0,mem_sphere_zero_iff_norm.mpr tubeE0_norm⟩
  have h := zonal_sphere_convolution_area 0 0 x x
  simp [zonalU,integral_const,smul_eq_mul] at h
  exact h

def tubeSphereProb : Measure TubeSphere :=
  ENNReal.ofReal (1/(2*π^2)) • tubeSphereArea

theorem tubeSphereProb_mass : tubeSphereProb univ=1 := by
  have hfin : tubeSphereArea univ≠⊤ := measure_ne_top _ _
  have harea : tubeSphereArea univ=ENNReal.ofReal (2*π^2) := by
    rw [←ENNReal.ofReal_toReal hfin]
    exact congrArg ENNReal.ofReal tubeSphereArea_real_mass
  unfold tubeSphereProb
  rw [Measure.smul_apply,smul_eq_mul,harea,←ENNReal.ofReal_mul]
  · field_simp [pi_ne_zero]
    simp
  · positivity

instance : IsProbabilityMeasure tubeSphereProb := ⟨tubeSphereProb_mass⟩

def zonalProjectionKernel (n : ℕ) (x y : TubeSphere) : ℝ :=
  (n+1:ℝ)*zonalU n ⟪(x:TubeE4),(y:TubeE4)⟫_ℝ

/-- Exact real projection-kernel law under normalized surface
probability. These kernels are symmetric and the Kronecker
law contains no degree multiplicity sum. -/
theorem zonalProjectionKernel_comp (m n : ℕ) (x y : TubeSphere) :
    (∫ z,zonalProjectionKernel m x z*zonalProjectionKernel n z y ∂tubeSphereProb)=
      if m=n then zonalProjectionKernel n x y else 0 := by
  unfold tubeSphereProb zonalProjectionKernel
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have he (z : TubeSphere) :
      (m+1:ℝ)*zonalU m ⟪(x:TubeE4),(z:TubeE4)⟫_ℝ*
        ((n+1:ℝ)*zonalU n ⟪(z:TubeE4),(y:TubeE4)⟫_ℝ)=
      ((m+1:ℝ)*(n+1:ℝ))*(zonalU m ⟪(x:TubeE4),(z:TubeE4)⟫_ℝ*
        zonalU n ⟪(z:TubeE4),(y:TubeE4)⟫_ℝ) := by ring
  simp_rw [he]
  rw [integral_const_mul,zonal_sphere_convolution_area]
  by_cases h:m=n
  · subst m
    rw [if_pos rfl,if_pos rfl]
    field_simp [pi_ne_zero] <;> ring
  · simp [h]

theorem zonalProjectionKernel_symm (n : ℕ) (x y : TubeSphere) :
    zonalProjectionKernel n x y=zonalProjectionKernel n y x := by
  unfold zonalProjectionKernel
  rw [real_inner_comm (y:TubeE4) (x:TubeE4)]

theorem zonalProjectionKernel_diag (n : ℕ) (x : TubeSphere) :
    zonalProjectionKernel n x x=(n+1:ℝ)^2 := by
  unfold zonalProjectionKernel zonalU
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.property,one_pow,
    Polynomial.Chebyshev.U_eval_one]
  push_cast <;> ring

#print axioms zonal_sphere_convolution_area
#print axioms tubeSphereProb_mass
#print axioms zonalProjectionKernel_comp
#print axioms zonalProjectionKernel_diag

end Wigner.Opposing.Tube
