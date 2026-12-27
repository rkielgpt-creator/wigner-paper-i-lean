module
public import OvalFrontierArcs
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-! Complexifying the real Cartesian boundary condition. Scalar real
power series lift coefficientwise with unchanged convergence radius.
Restriction back to the real axis preserves both derivatives of the
original parametrization and hence the signed turning determinant. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock

variable {r : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}

/-- A scalar real analytic germ has a holomorphic extension near its
base point. The agreement holds on a neighbourhood in the real axis. -/
theorem exists_holomorphic_extension (hf : AnalyticAt ℝ f r) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ u : ℝ in 𝓝 r, F u = (f u:ℂ) := by
  obtain ⟨p,R,hp⟩ := hf
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n => (p.coeff n:ℂ))
  have he : q.radius = p.radius := by
    simp only [q,FormalMultilinearSeries.radius,FormalMultilinearSeries.norm_apply_eq_norm_coef,
      FormalMultilinearSeries.coeff_ofScalars,Complex.norm_real]
  have hq : 0 < q.radius := he.symm ▸ hp.r_pos.trans_le hp.r_le
  refine ⟨fun z => q.sum (z-r),?_,?_⟩
  · have ha : AnalyticAt ℂ q.sum ((r:ℂ)-r) := by
      rw [sub_self]
      exact (q.hasFPowerSeriesOnBall hq).analyticAt
    exact ha.fun_comp (f := fun z : ℂ => z-r) (analyticAt_id.fun_sub analyticAt_const)
  · have ht : Tendsto (fun u : ℝ => u-r) (𝓝 r) (𝓝 0) := by
      simpa using (show ContinuousAt (fun u : ℝ => u-r) r by fun_prop).tendsto
    filter_upwards [ht.eventually (Metric.eball_mem_nhds _ hp.r_pos)] with u hu
    have h : f u = p.sum (u-r) := by simpa using hp.sum hu
    rw [h,← Complex.ofReal_sub,FormalMultilinearSeries.sum,FormalMultilinearSeries.sum,
      Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [q,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem holomorphic_extension_deriv (hf : AnalyticAt ℝ f r) (hF : AnalyticAt ℂ F r)
    (he : ∀ᶠ u : ℝ in 𝓝 r, F u = (f u:ℂ)) :
    ∀ᶠ u : ℝ in 𝓝 r, deriv F u = ((deriv f u : ℝ) : ℂ) := by
  filter_upwards [hf.eventually_analyticAt,Complex.continuous_ofReal.continuousAt.eventually
    hF.eventually_analyticAt,eventually_eventually_nhds.mpr he] with u hu hv h
  have h' : (fun y : ℝ => F y) =ᶠ[𝓝 u] fun y : ℝ => (f y:ℂ) := h
  exact hv.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm.trans
    (h'.deriv_eq.trans hu.differentiableAt.hasDerivAt.ofReal_comp.deriv)

/-- At each frontier point, a real analytic arc on the frontier has
nonzero signed velocity-acceleration determinant. Regularity follows
from this determinant condition. -/
def RealAnalyticFrontier (K : Set ℂ) : Prop :=
  ∀ z ∈ frontier K, ∃ (X Y : ℝ → ℝ) (r : ℝ),
    AnalyticAt ℝ X r ∧ AnalyticAt ℝ Y r ∧ coordinate (X r) (Y r) = z ∧
    (∀ᶠ u : ℝ in 𝓝 r, coordinate (X u) (Y u) ∈ frontier K) ∧
    deriv X r * deriv (deriv Y) r - deriv Y r * deriv (deriv X) r ≠ 0

theorem RealAnalyticFrontier.complex_arcs {K : Set ℂ} (harc : RealAnalyticFrontier K) :
    ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0 := by
  intro z hz
  obtain ⟨X,Y,r,hX,hY,he,hb,hd⟩ := harc z hz
  obtain ⟨F,hF,hf⟩ := exists_holomorphic_extension hX
  obtain ⟨G,hG,hg⟩ := exists_holomorphic_extension hY
  let P : PlaneArc := ⟨F,G⟩
  have h₁ := holomorphic_extension_deriv hX hF hf
  have h₂ := holomorphic_extension_deriv hY hG hg
  have h₃ := holomorphic_extension_deriv hX.deriv hF.deriv h₁
  have h₄ := holomorphic_extension_deriv hY.deriv hG.deriv h₂
  have hdet : P.turningDet r ≠ 0 := by
    dsimp only [P,PlaneArc.turningDet]
    rw [h₁.self_of_nhds,h₂.self_of_nhds,h₃.self_of_nhds,h₄.self_of_nhds,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hd
  have hpoint : ∀ᶠ u : ℝ in 𝓝 r, P.point u = coordinate (X u) (Y u) := by
    filter_upwards [hf,hg] with u hx hy
    simp only [P,PlaneArc.point,hx,hy,Complex.ofReal_re]
  refine ⟨P,r,⟨hF,hG,?_,?_,?_⟩,hpoint.self_of_nhds.trans he,hdet⟩
  · filter_upwards [hf,hg] with u hx hy
    simp only [P,hx,hy,Complex.ofReal_im,and_self]
  · filter_upwards [hpoint,hb] with u hu hv
    exact hu.symm ▸ hv
  · by_contra! hm
    exact hdet (by simp [PlaneArc.turningDet,hm.1,hm.2])

#print axioms exists_holomorphic_extension
#print axioms holomorphic_extension_deriv
#print axioms RealAnalyticFrontier.complex_arcs
end Wigner.Oval
