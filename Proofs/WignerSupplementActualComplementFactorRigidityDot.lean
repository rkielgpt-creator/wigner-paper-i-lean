module
public import WignerSupplementActualPureLeftBodiesDot

@[expose] public section

/-! Analytic complement-factor rigidity for a local matrix
subgroup chart. If Z=U(1+B), both Z and U have left body in
the chosen Lie subspace, and the complement factor is fixed by
a linear projection killing their left bodies, then B=0 near
the identity. The proof is a literal homogeneous product ODE
coefficient induction; no unformalized ODE uniqueness theorem
or subgroup closedness assumption is needed. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset
open scoped Topology ContDiff BigOperators

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [CompleteSpace R] in
theorem ordinaryTaylorCoeff_sub_ring_dot (f g : ℝ → R) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ordinaryTaylorCoeffDot (fun t => f t-g t) n =
      ordinaryTaylorCoeffDot f n-ordinaryTaylorCoeffDot g n := by
  simp only [sub_eq_add_neg]
  rw [ordinaryTaylorCoeff_add_dot _ _ n hf hg.neg,ordinaryTaylorCoeff_neg_dot]

/-- A genuine analytic solution of the homogeneous product
equation B′=P(BV−UB), B(0)=0, is identically zero near 0.
The analytic coefficients of both products at order n only
involve B coefficients of order at most n. -/
theorem analyticHomogeneousProductODE_zero_dot
    (B U V : ℝ → R) (P : R →L[ℝ] R)
    (hB : AnalyticAt ℝ B 0) (hU : AnalyticAt ℝ U 0) (hV : AnalyticAt ℝ V 0) (hB₀ : B 0=0)
    (hODE : deriv B =ᶠ[𝓝 0] (fun t => P (B t*V t-U t*B t))) :
    B =ᶠ[𝓝 0] (fun _ => 0) := by
  have hzero : ∀ n : ℕ, ordinaryTaylorCoeffDot B n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa only [ordinaryTaylorCoeff_zero_dot] using hB₀
      | succ n =>
        have h₁ : (∑ k ∈ range (n+1), ordinaryTaylorCoeffDot B k *
            ordinaryTaylorCoeffDot V (n-k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [ih k (Finset.mem_range.mp hk),zero_mul]
        have h₂ : (∑ k ∈ range (n+1), ordinaryTaylorCoeffDot U k *
            ordinaryTaylorCoeffDot B (n-k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [ih (n-k) ((Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _)),mul_zero]
        have h := ordinaryTaylorCoeff_congr_dot hODE n
        rw [ordinaryTaylorCoeff_deriv_dot,
          ordinaryTaylorCoeff_clm_comp_dot P (fun t => B t * V t - U t * B t) n
            ((hB.mul hV).sub (hU.mul hB)).contDiffAt,
          ordinaryTaylorCoeff_sub_ring_dot (fun t => B t * V t) (fun t => U t * B t) n (hB.mul hV).contDiffAt (hU.mul hB).contDiffAt,
          ordinaryTaylorCoeff_mul_dot _ _ n hB.contDiffAt hV.contDiffAt,
          ordinaryTaylorCoeff_mul_dot _ _ n hU.contDiffAt hB.contDiffAt,
          h₁,h₂,sub_zero,map_zero] at h
        exact (smul_eq_zero.mp h).resolve_left (by positivity : ((n+1:ℕ):ℝ) ≠ 0)
  obtain ⟨p,r,hp⟩ := hB
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hp.r_pos] with t ht
  have h := ordinaryTaylorCoeff_hasSum_onBall_dot B p r hp t ht
  simp only [hzero,smul_zero] at h
  exact h.unique hasSum_zero

#print axioms ordinaryTaylorCoeff_sub_ring_dot
#print axioms analyticHomogeneousProductODE_zero_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter
open scoped Matrix.Norms.Operator Topology ContDiff

/-- Exact actual derivative of the complement in the
factorization Z=U(1+B). The two body terms are the ordinary
left logarithmic derivatives of the actual curves. -/
theorem paperMatrixComplementFactor_deriv_eventually_dot {d : ℕ}
    (Z U B : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (hU : AnalyticAt ℝ U 0) (hB : AnalyticAt ℝ B 0)
    (hZ₀ : Z 0=1) (hU₀ : U 0=1)
    (hFactor : Z =ᶠ[𝓝 0] (fun t => U t*(1+B t))) :
    deriv B =ᶠ[𝓝 0] (fun t =>
      paperMatrixLeftBodyDot Z t-paperMatrixLeftBodyDot U t+
        B t*paperMatrixLeftBodyDot Z t-paperMatrixLeftBodyDot U t*B t) := by
  have hZu : ∀ᶠ t in 𝓝 0, IsUnit (Z t) :=
    hZ.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (Z 0) by rw [hZ₀]; exact isUnit_one))
  have hUu : ∀ᶠ t in 𝓝 0, IsUnit (U t) :=
    hU.continuousAt.eventually (Units.isOpen.eventually_mem
      (show IsUnit (U 0) by rw [hU₀]; exact isUnit_one))
  have hUd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ U t := by
    filter_upwards [(hU.contDiffAt : ContDiffAt ℝ 1 U 0).eventually (by simp)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hBd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ B t := by
    filter_upwards [(hB.contDiffAt : ContDiffAt ℝ 1 B 0).eventually (by simp)] with t ht
    exact ht.differentiableAt (by norm_num)
  filter_upwards [hZu,hUu,hUd,hBd,hFactor,hFactor.deriv] with t hzu huu hud hbd hfac hfac'
  have hzu' := (Matrix.isUnit_iff_isUnit_det _).mp hzu
  have huu' := (Matrix.isUnit_iff_isUnit_det _).mp huu
  have hzi : Z t*(Z t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hzu'
  have hui : (U t)⁻¹*U t = 1 := Matrix.nonsing_inv_mul _ huu'
  have hZD : Z t*paperMatrixLeftBodyDot Z t = deriv Z t := by
    rw [paperMatrixLeftBodyDot,←mul_assoc,hzi,Matrix.one_mul]
  have hprod : deriv Z t = deriv U t*(1+B t)+U t*deriv B t :=
    hfac'.trans ((hud.hasDerivAt.mul (hbd.hasDerivAt.const_add (1:Mat d))).deriv)
  have h₁ : (U t)⁻¹*deriv Z t = paperMatrixLeftBodyDot U t*(1+B t)+deriv B t := by
    calc
      _ = (U t)⁻¹*(deriv U t*(1+B t)+U t*deriv B t) := by rw [hprod]
      _ = ((U t)⁻¹*deriv U t)*(1+B t)+((U t)⁻¹*U t)*deriv B t := by noncomm_ring
      _ = _ := by rw [hui,Matrix.one_mul,paperMatrixLeftBodyDot]
  have h₂ : (U t)⁻¹*deriv Z t = (1+B t)*paperMatrixLeftBodyDot Z t := by
    calc
      _ = (U t)⁻¹*(Z t*paperMatrixLeftBodyDot Z t) := by rw [hZD]
      _ = ((U t)⁻¹*U t)*(1+B t)*paperMatrixLeftBodyDot Z t := by rw [hfac]; noncomm_ring
      _ = _ := by rw [hui,Matrix.one_mul]
  calc
    _ = (paperMatrixLeftBodyDot U t*(1+B t)+deriv B t) -
        paperMatrixLeftBodyDot U t*(1+B t) := by abel
    _ = (1+B t)*paperMatrixLeftBodyDot Z t-paperMatrixLeftBodyDot U t*(1+B t) := by
      rw [←h₁,h₂]
    _ = _ := by noncomm_ring

/-- If both actual body velocities have zero complement
projection, a complement factor in an analytic local chart
must vanish. This is the exact local integration argument for
the future second-kind generated Lie subgroup chart. -/
theorem paperMatrixComplementFactor_zero_dot {d : ℕ}
    (Z U B : ℝ → Mat d) (P : Mat d →L[ℝ] Mat d)
    (hZ : AnalyticAt ℝ Z 0) (hU : AnalyticAt ℝ U 0) (hB : AnalyticAt ℝ B 0)
    (hZ₀ : Z 0=1) (hU₀ : U 0=1) (hB₀ : B 0=0)
    (hFactor : Z =ᶠ[𝓝 0] (fun t => U t*(1+B t)))
    (hBfixed : (fun t => P (B t)) =ᶠ[𝓝 0] B)
    (hLeftZ : ∀ᶠ t in 𝓝 0, P (paperMatrixLeftBodyDot Z t) = 0)
    (hLeftU : ∀ᶠ t in 𝓝 0, P (paperMatrixLeftBodyDot U t) = 0) :
    B =ᶠ[𝓝 0] (fun _ => 0) := by
  have hpD : deriv (fun t => P (B t)) =ᶠ[𝓝 0] (fun t => P (deriv B t)) := by
    filter_upwards [(hB.contDiffAt : ContDiffAt ℝ 1 B 0).eventually (by simp)] with t ht
    exact (P.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hpFix := hpD.symm.trans hBfixed.deriv
  have hFull := paperMatrixComplementFactor_deriv_eventually_dot Z U B hZ hU hB hZ₀ hU₀ hFactor
  have hODE : deriv B =ᶠ[𝓝 0] (fun t =>
      P (B t*paperMatrixLeftBodyDot Z t-paperMatrixLeftBodyDot U t*B t)) := by
    filter_upwards [hpFix,hFull,hLeftZ,hLeftU] with t hfix he hz hu
    calc
      _ = P (deriv B t) := hfix.symm
      _ = _ := by rw [he,map_sub,map_add,map_sub,hz,hu,sub_self,zero_add,map_sub]
  exact analyticHomogeneousProductODE_zero_dot B
    (paperMatrixLeftBodyDot U) (paperMatrixLeftBodyDot Z) P
    hB (paperMatrixLeftBody_analytic_dot U hU hU₀)
      (paperMatrixLeftBody_analytic_dot Z hZ hZ₀) hB₀ hODE

#print axioms paperMatrixComplementFactor_deriv_eventually_dot
#print axioms paperMatrixComplementFactor_zero_dot
end Flandrin.Graph
