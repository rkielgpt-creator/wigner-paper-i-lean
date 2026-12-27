module
public import WignerSupplementLocalFourierAmplitudeDot
public import SupplementGraphWeyl

@[expose] public section

/-! Actual unnormalized local Weyl coefficients. The determinant
amplitude is discharged by the Schwartz construction, and the
actual unitary is the calibrated graph on the finite mask's
support. The separate uniform normalized-mask bound remains the
input from the physical graph, scalar transfer and Schur proof. -/

noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Complex Set Flandrin Flandrin.Graph Flandrin.FixedCount
open scoped Matrix SchwartzMap ComplexInnerProductSpace

def localGraphWeylCoefficientDot {d : ℕ} (P Q : Mat d)
    (p : ℝ × ℝ) (u v : PhysicalH d) : ℂ :=
  ∫ x : PhaseX d, totalSymbol (graphLocalQuadraticDot P Q p) x *
    wignerPhase u v x ∂phaseVolume d

theorem localGraphWeylCoefficient_eq_dot {d : ℕ} (P Q : Mat d)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (p : ℝ × ℝ)
    (hdet : 0 < localGraphDetDot P Q (WithLp.toLp 2 p))
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    localGraphWeylCoefficientDot P Q p u v =
      (Real.sqrt (localGraphDetDot P Q (WithLp.toLp 2 p)) : ℂ)⁻¹ *
        ⟪v,physical (graphLocalQuadraticDot P Q p) u⟫ := by
  let L := graphLocalQuadraticDot P Q p
  have hs : L.IsSymm := graphLocalQuadratic_symm_dot P Q hP hQ p
  have hd : 0 < (1+paperJ d*L).det := hdet
  have hi : IsUnit (1-paperJ d*L).det := by
    rw [cayley_det_sign hs]
    exact isUnit_iff_ne_zero.mpr hd.ne'
  rw [localGraphWeylCoefficientDot, total_weyl hs hi hu hv]
  change ⟪v,(factor L:ℂ)⁻¹ • physical L u⟫ =
    (Real.sqrt ((1+paperJ d*L).det) : ℂ)⁻¹ * ⟪v,physical L u⟫
  rw [inner_smul_right, factor, abs_of_pos hd]

def literalLocalGraphMaskWeylDot {d : ℕ} (P Q : Mat d)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (u v : PhysicalH d) : ℂ :=
  ∫ z : MaskPoint s, maskKernel s ψ χ a b r z *
    localGraphWeylCoefficientDot P Q (maskArgs r z.1 z.2) u v
      ∂maskMeasure s

/-- Exact equality to the weighted finite-mask pairing on the
literal support. The local graph need not be identified outside. -/
theorem literalLocalGraphMaskWeyl_eq_dot {d : ℕ} (P Q : Mat d)
    (hP : P.IsSymm) (hQ : Q.IsSymm)
    (U : LocalFamily d) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (A r : ℝ) (hr : 0 < r)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (μ : 𝓢(LocalFourierPlaneDot,ℂ))
    (hamp : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
      0 < localGraphDetDot P Q (WithLp.toLp 2 p) ∧
      μ (WithLp.toLp 2 p) = (Real.sqrt
        (localGraphDetDot P Q (WithLp.toLp 2 p)) : ℂ)⁻¹)
    (hUeq : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
      U p.1 p.2 = physical (graphLocalQuadraticDot P Q p))
    (a b : ℝ) (v u : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    literalLocalGraphMaskWeylDot P Q s ψ χ a b r u v =
      ∫ z : MaskPoint s, μ (WithLp.toLp 2 (maskArgs r z.1 z.2)) *
        (maskKernel s ψ χ a b r z *
          ⟪v,U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 u⟫)
          ∂maskMeasure s := by
  unfold literalLocalGraphMaskWeylDot
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : maskKernel s ψ χ a b r z = 0
  · simp [hz]
  have hw : maskWeight ψ χ a b r z.1 z.2 ≠ 0 := hz
  have hsmall := maskArgs_small hr z.1
    (maskWeight_support (hψ z.1 z.1.2) (hχ z.1 z.1.2) a b r hw)
  have ha := hamp _ hsmall.1 hsmall.2
  rw [localGraphWeylCoefficient_eq_dot P Q hP hQ _ ha.1 u v hu hv,
    ← hUeq _ hsmall.1 hsmall.2, ha.2]
  ring

/-- One radius and one amplitude cost for all smaller scales,
arbitrary finite masks, both character frequencies, and all
Schwartz pairs. Normalized operator bound B is the exact input
established by the author's graph/band/Schur chain. -/
theorem literalLocalGraphMaskWeyl_uniform_dot {d : ℕ} (P Q : Mat d)
    (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (U : LocalFamily d) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
        (A B : ℝ), 0 ≤ B →
      ∀ (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
        (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
        (hχ : ∀ p ∈ s, LocalBump (χ p) A),
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
          U p.1 p.2 = physical (graphLocalQuadraticDot P Q p)) →
      (∀ a b : ℝ, ‖finiteLocalMaskCLMDot U s ψ χ A a b r hU hψ hχ‖ ≤ B) →
      ∀ (a b : ℝ) (v u : PhysicalH d), IsSchwartzWave u → IsSchwartzWave v →
        ‖literalLocalGraphMaskWeylDot P Q s ψ χ a b r u v‖ ≤
          C * (B*‖v‖*‖u‖) := by
  obtain ⟨r₀,hr₀,μ,hμ⟩ := localGraphSchwartzAmplitude_exists_dot P Q
  let C := ∫ ξ, ‖localFourierDensityDot μ ξ‖
  refine ⟨r₀,C,hr₀,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro r hr hrr U s ψ χ A B hB hU hψ hχ hUeq hbound a b v u hu hv
  have hamp (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r) (hy : |p.2| ≤ 2*r) :=
    hμ p (by linarith : |p.1| ≤ 15*r₀) (by linarith : |p.2| ≤ 15*r₀)
  rw [literalLocalGraphMaskWeyl_eq_dot P Q hP hQ U s ψ χ A r hr
    hψ hχ μ hamp hUeq a b v u hu hv]
  exact finiteLocalMaskSchwartzAmplitude_bound_dot U s ψ χ A r B hB
    hU hψ hχ hbound μ a b v u

#print axioms localGraphWeylCoefficient_eq_dot
#print axioms literalLocalGraphMaskWeyl_eq_dot
#print axioms literalLocalGraphMaskWeyl_uniform_dot
end Wigner.SupplementPV
