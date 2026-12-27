module
public import HermiteTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Completeness of the physical Hermite system in complex L²

Test a vanishing Fourier transform against inverse Fourier transforms
of Schwartz functions.  Density then proves uniqueness in L¹ ∩ L²,
which we apply to the Gaussian-windowed vector.
-/
noncomputable section
namespace Wigner.Fock
open MeasureTheory MeasureTheory.Measure Filter Topology Real FourierTransform
open scoped ComplexConjugate SchwartzMap

theorem fourier_test_zero {g : ℝ → ℂ} (hg : Integrable g) (hF : 𝓕 g = 0)
    (φ : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, φ x * g x) = 0 := by
  have H (ψ : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, 𝓕 ψ x * g x) = ∫ x : ℝ, ψ x * 𝓕 g x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner ψ.integrable hg
  simpa [hF] using H (𝓕⁻ φ)

theorem fourier_unique_L1_L2 {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2)
    (hF : 𝓕 g = 0) : g =ᵐ[volume] 0 := by
  let G := hg₂.star.toLp _
  have hgφ (φ : 𝓢(ℝ, ℂ)) : inner ℂ G (φ.toLp 2) = 0 := by
    rw [L2.inner_def, ← fourier_test_zero hg hF φ]
    apply integral_congr_ae
    filter_upwards [hg₂.star.coeFn_toLp, φ.coeFn_toLp (p := 2) (by norm_num)] with x hx hy
    rw [show G x = star (g x) from hx, hy, RCLike.inner_apply]
    simp
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  have he : (fun f : Lp ℂ 2 (volume : Measure ℝ) => inner ℂ G f) = fun _ => 0 :=
    hd.equalizer (continuous_const.inner continuous_id) continuous_const (funext hgφ)
  have hG : G = 0 := inner_self_eq_zero.mp (congrFun he G)
  have hz := hg₂.star.coeFn_toLp.symm
  rw [show hg₂.star.toLp _ = 0 from hG] at hz
  filter_upwards [hz.trans (Lp.coeFn_zero ℂ 2 volume)] with x hx
  exact star_eq_zero.mp hx

theorem hermite_complete {h : ℝ} (hh : 0 < h) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ n, inner ℂ (hermiteLp hh n) f = 0) : f = 0 := by
  have hi := (Lp.memLp f).integrable_mul (hermite_memLp hh 0)
  have h₂ : MemLp (fun x => f x * hermite h 0 x) 2 := by
    apply (((Lp.memLp f).norm).mul_const ((√(√(π*h)))⁻¹)).mono'
      hi.aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hermite_zero_bound h x hh) (norm_nonneg _)
  have hz := fourier_unique_L1_L2 hi h₂ (fourier_window_vanishes hh hf)
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [hz] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (hermite_zero_ne hh x)

theorem hermite_orthogonal_eq_bot {h : ℝ} (hh : 0 < h) :
    (Submodule.span ℂ (Set.range (hermiteLp hh)))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply hermite_complete hh
  intro n
  exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span (Set.mem_range_self n))

def hermiteBasis {h : ℝ} (hh : 0 < h) : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (hermiteLp_orthonormal hh) (hermite_orthogonal_eq_bot hh)

theorem hermiteBasis_coe {h : ℝ} (hh : 0 < h) : ⇑(hermiteBasis hh) = hermiteLp hh :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem hermite_expansion {h : ℝ} (hh : 0 < h) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => inner ℂ (hermiteLp hh n) f • hermiteLp hh n) f := by
  simpa only [HilbertBasis.repr_apply_apply, hermiteBasis_coe] using
    (hermiteBasis hh).hasSum_repr f

theorem hermite_parseval {h : ℝ} (hh : 0 < h) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => ‖inner ℂ (hermiteLp hh n) f‖^2) (‖f‖^2) := by
  simpa only [hermiteBasis_coe] using (hermiteBasis hh).hasSum_norm_inner_sq f

#print axioms fourier_unique_L1_L2
#print axioms hermite_complete
#print axioms hermiteBasis
#print axioms hermite_expansion
#print axioms hermite_parseval
end Wigner.Fock
