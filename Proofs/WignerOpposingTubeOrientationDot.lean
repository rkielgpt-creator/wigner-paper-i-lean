module
public import WignerOpposingTubeSphereMomentDot
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Module

@[expose] public section


/-! Actual orientation of any two unit vectors in Euclidean four-space
by two Householder reflections, and invariance of the actual
Haar-to-sphere measure, proved from its cone definition. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Wigner.Opposing.Tube
open MeasureTheory Real Set Metric
open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]

def tubeHouseholder (a b : E) : E≃ₗᵢ[ℝ]E :=
  (Submodule.span ℝ ({a-b}:Set E))ᗮ.reflection

theorem tubeHouseholder_apply (a b x : E) :
    tubeHouseholder a b x =
      x-(2*(⟪a-b,x⟫_ℝ/‖a-b‖^2)) • (a-b) := by
  unfold tubeHouseholder
  rw [Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  module

theorem tubeHouseholder_moves {a b : E} (h : ‖a‖=‖b‖) :
    tubeHouseholder a b a=b := by
  rw [tubeHouseholder_apply]
  by_cases hab:a=b
  · simp [hab]
  have hn : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have he : 2*⟪a-b,a⟫_ℝ=‖a-b‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm b a,h]
    ring
  have he' : 2*(⟪a-b,a⟫_ℝ/‖a-b‖^2)=1 := by
    field_simp [hn.ne'] <;> linarith
  rw [he',one_smul]
  abel

theorem tubeHouseholder_fixes {a b x : E}
    (h : ⟪a-b,x⟫_ℝ=0) : tubeHouseholder a b x=x := by
  rw [tubeHouseholder_apply,h]
  simp

section SphereMeasure
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def tubeSphereEquiv (L : E≃ₗᵢ[ℝ]E) :
    sphere (0:E) 1 ≃ᵐ sphere (0:E) 1 where
  toFun x := ⟨L (x:E),by
    rw [mem_sphere_zero_iff_norm,L.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property⟩
  invFun x := ⟨L.symm (x:E),by
    rw [mem_sphere_zero_iff_norm,L.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property⟩
  left_inv x := Subtype.ext (L.symm_apply_apply _)
  right_inv x := Subtype.ext (L.apply_symm_apply _)
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact L.continuous.measurable.comp measurable_subtypeVal
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact L.symm.continuous.measurable.comp measurable_subtypeVal

theorem tubeSphereEquiv_measurePreserving (L : E≃ₗᵢ[ℝ]E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hL : MeasurePreserving L μ μ) :
    MeasurePreserving (tubeSphereEquiv L) μ.toSphere μ.toSphere := by
  refine ⟨(tubeSphereEquiv L).measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (tubeSphereEquiv L).measurable hs,
    μ.toSphere_apply' ((tubeSphereEquiv L).measurable hs),μ.toSphere_apply' hs]
  have hcone : Ioo (0:ℝ) 1 • ((↑) '' (tubeSphereEquiv L ⁻¹' s)) =
      L ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s)) := by
    ext z
    constructor
    · rintro ⟨r,hr,u,⟨x,hx,rfl⟩,rfl⟩
      change L (r • (x:E))∈Ioo (0:ℝ) 1 • ((↑) '' s)
      refine ⟨r,hr,(L (x:E)),⟨tubeSphereEquiv L x,hx,rfl⟩,?_⟩
      exact (L.map_smul r (x:E)).symm
    · intro hz
      change L z∈Ioo (0:ℝ) 1 • ((↑) '' s) at hz
      rcases hz with ⟨r,hr,u,⟨x,hx,rfl⟩,he⟩
      refine ⟨r,hr,L.symm (x:E),⟨(tubeSphereEquiv L).symm x,?_,rfl⟩,?_⟩
      · simpa using hx
      · apply L.injective
        rw [L.map_smul,L.apply_symm_apply]
        exact he
  rw [hcone]
  congr 1
  -- The cone is measurable as the image under the inverse polar
  -- homeomorphism on the actual nonzero subtype.
  have hconeMeas : MeasurableSet (Ioo (0:ℝ) 1 • ((fun x : sphere (0:E) 1 => (x:E)) '' s)) := by
    let P := homeomorphUnitSphereProd E
    let A := s ×ˢ Iio (⟨1,by norm_num⟩ : Ioi (0:ℝ))
    have h := ((MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E)).compl).comp
      (Homeomorph.measurableEmbedding P.symm))
    have hset : Ioo (0:ℝ) 1 • ((fun x : sphere (0:E) 1 => (x:E)) '' s)=(Subtype.val ∘ P.symm) '' A := by
      ext z
      constructor
      · rintro ⟨r,hr,u,⟨x,hx,rfl⟩,rfl⟩
        refine ⟨(x,⟨r,hr.1⟩),⟨hx,hr.2⟩,?_⟩
        simp [P]
      · rintro ⟨p,hp,rfl⟩
        refine ⟨(p.2:ℝ),⟨p.2.property,hp.2⟩,(p.1:E),⟨p.1,hp.1,rfl⟩,?_⟩
        simp [P]
    rw [hset]
    exact h.measurableSet_image.mpr (hs.prod measurableSet_Iio)
  calc
    _ = (Measure.map L μ) (Ioo (0:ℝ) 1 • ((↑) '' s)) :=
      (Measure.map_apply hL.measurable hconeMeas).symm
    _ = _ := by rw [hL.map_eq]

theorem tubeSphere_integral_invariant (L : E≃ₗᵢ[ℝ]E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hL : MeasurePreserving L μ μ)
    (f : sphere (0:E) 1→ℝ) :
    (∫ x,f (tubeSphereEquiv L x) ∂μ.toSphere)=∫ x,f x ∂μ.toSphere :=
  (tubeSphereEquiv_measurePreserving L μ hL).integral_comp' f

end SphereMeasure

def tubeE0 : TubeE4 := WithLp.toLp 2 ((1:ℂ),0)
def tubeE1 : TubeE4 := WithLp.toLp 2 (Complex.I,0)

theorem tubeE0_inner (z : TubeE4) : ⟪tubeE0,z⟫_ℝ=z.fst.re := by
  simp [tubeE0,WithLp.prod_inner_apply,Complex.inner]

theorem tubeE1_inner (z : TubeE4) : ⟪tubeE1,z⟫_ℝ=z.fst.im := by
  simp [tubeE1,WithLp.prod_inner_apply,Complex.inner,Complex.mul_re]

theorem tubeE0_norm : ‖tubeE0‖=1 := by
  have h := real_inner_self_eq_norm_sq tubeE0
  rw [tubeE0_inner] at h
  change (1:ℝ)=_ at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h.symm)

theorem tubeE1_norm : ‖tubeE1‖=1 := by
  have h := real_inner_self_eq_norm_sq tubeE1
  rw [tubeE1_inner] at h
  change (1:ℝ)=_ at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h.symm)

theorem tubeE01_inner : ⟪tubeE0,tubeE1⟫_ℝ=0 := by
  rw [tubeE0_inner]
  rfl

/-- One simultaneous real orthogonal coordinate frame for any two
unit vectors, including degenerate coincidences and antipodes. -/
theorem tube_two_unit_orientation (x y : TubeE4) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ∃ (L : TubeE4≃ₗᵢ[ℝ]TubeE4) (φ : ℝ), φ∈Icc 0 π ∧
      L x=tubeE0 ∧ L y=cos φ • tubeE0+sin φ • tubeE1 ∧
      ⟪x,y⟫_ℝ=cos φ := by
  let L1 := tubeHouseholder x tubeE0
  have hx1 : L1 x=tubeE0 := tubeHouseholder_moves (hx.trans tubeE0_norm.symm)
  let y1 := L1 y
  have hy1 : ‖y1‖=1 := (L1.norm_map y).trans hy
  let a := ⟪tubeE0,y1⟫_ℝ
  have ha : |a|≤1 := by
    have h := abs_real_inner_le_norm tubeE0 y1
    simpa [a,tubeE0_norm,hy1] using h
  let φ := Real.arccos a
  have hφ : φ∈Icc 0 π := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hcos : cos φ=a := Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  let Y := (Real.cos φ) • tubeE0+(Real.sin φ) • tubeE1
  have hY : ‖Y‖=1 := by
    have he : ‖Y‖^2=cos φ^2+sin φ^2 := by
      unfold Y
      rw [←real_inner_self_eq_norm_sq]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,tubeE0_norm,tubeE1_norm,tubeE01_inner,
        show ⟪tubeE1,tubeE0⟫_ℝ=0 by rw [real_inner_comm tubeE0 tubeE1,tubeE01_inner]]
      simp only [mul_one,mul_zero,add_zero,zero_add,sq_abs] <;> ring
    rw [cos_sq_add_sin_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (by norm_num))
  have horth : ⟪y1-Y,tubeE0⟫_ℝ=0 := by
    rw [inner_sub_left,real_inner_comm tubeE0 y1]
    change a-⟪Y,tubeE0⟫_ℝ=0
    unfold Y
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,tubeE0_norm,
      show ⟪tubeE1,tubeE0⟫_ℝ=0 by rw [real_inner_comm tubeE0 tubeE1,tubeE01_inner],hcos]
    ring
  let L2 := tubeHouseholder y1 Y
  refine ⟨L1.trans L2,φ,hφ,?_ ,?_ ,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,hx1]
    exact tubeHouseholder_fixes horth
  · change L2 y1=Y
    exact tubeHouseholder_moves (a:=y1) (b:=Y) (hy1.trans hY.symm)
  · rw [←L1.inner_map_map,hx1]
    exact hcos.symm

#print axioms tubeHouseholder_moves
#print axioms tubeSphere_integral_invariant
#print axioms tube_two_unit_orientation

end Wigner.Opposing.Tube
