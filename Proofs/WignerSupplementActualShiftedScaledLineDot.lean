module
public import WignerSupplementActualUniformNormalizedDerivativesDot

@[expose] public section

/-! The actual one-axis normalized ordinary left body carries
one additional scale power relative to its own ordinary Taylor
index. This receiver turns the literal shifted-coordinate
coefficient tail into uniform true one-variable derivatives,
using the already proved actual two-variable convergence and
M-test machinery, not a new approximation. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem ordinaryBivariateTaylorCoeff_constSecond_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (i j : ℕ) :
    ordinaryBivariateTaylorCoeffDot (fun x _ : ℝ => f x) i j =
      if j=0 then ordinaryTaylorCoeffDot f i else 0 :=
  ordinaryTaylorCoeff_const_dot _ _

/-- Arbitrary frame-dependent actual first-axis scaled
left-body derivative estimates, with the extra actual scale
factor in the function itself and in its coefficient tail. -/
theorem paperActualShiftedScaledLine_uniformDerivative_dot {Θ : Type*}
    (f : ℝ → E) (hf : AnalyticAt ℝ f 0) (L : Θ → ℝ → ℝ → E →L[ℝ] F)
    (C K T : ℝ) (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 1 ≤ T) (D : ℕ)
    (hcoef : ∀ θ : Θ, ∀ δ η : ℝ, δ ∈ Ioc 0 1 → η ∈ Ioc 0 1 → ∀ n : ℕ,
      ‖L θ δ η (δ^(n+1) • ordinaryTaylorCoeffDot f n)‖ ≤ C*K^n*δ^(n-D)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ : Θ, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        ∀ x : ℝ, x ∈ Ioo (-T) T →
          ‖iteratedDeriv p (fun t => L θ δ η (δ • f (δ*t))) x‖ ≤ M := by
  let g := fun x _ : ℝ => f x
  have hg : AnalyticAt ℝ (fun z : ℝ×ℝ => g z.1 z.2) 0 :=
    hf.compContinuousLinearMap (u:=ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨C₀,K₀,hC₀,hK₀,hGeom⟩ := ordinaryTaylorCoeff_analytic_geometric_dot f hf
  have hGeom' (i j : ℕ) : ‖ordinaryBivariateTaylorCoeffDot g i j‖ ≤ C₀*K₀^(i+j) := by
    rw [ordinaryBivariateTaylorCoeff_constSecond_dot f i j]
    by_cases hj : j=0
    · subst j
      simpa only [ite_true,Nat.add_zero] using hGeom i
    · simp only [hj,ite_false,norm_zero]
      positivity
  obtain ⟨r,hr,hTrue⟩ := ordinaryBivariateTaylor_hasSum_abs_dot g hg C₀ K₀ hC₀ hK₀ hGeom'
  let L' := fun θ δ η => δ • L θ δ η
  have hsmul (θ : Θ) (δ η : ℝ) (w : E) :
      L' θ δ η w = L θ δ η (δ • w) := (map_smul (L θ δ η) δ w).symm
  have hcoef' (θ : Θ) (δ η : ℝ) (hδ : δ ∈ Ioc 0 1) (hη : η ∈ Ioc 0 1) (i j : ℕ) :
      ‖paperScaledTaylorCoordinateDot g L' θ δ η (i,j)‖ ≤ C*K^(i+j)*δ^(i-D)*η^(j-0) := by
    by_cases hj : j=0
    · subst j
      have he : paperScaledTaylorCoordinateDot g L' θ δ η (i,0) =
          L θ δ η (δ^(i+1) • ordinaryTaylorCoeffDot f i) := by
        simp only [paperScaledTaylorCoordinateDot,g,ordinaryBivariateTaylorCoeff_constSecond_dot f,
          ite_true,pow_zero,mul_one,hsmul,smul_smul,pow_succ,mul_comm]
      rw [he]
      simpa only [Nat.add_zero,Nat.sub_zero,pow_zero,mul_one] using hcoef θ δ η hδ hη i
    · simp only [paperScaledTaylorCoordinateDot,g,ordinaryBivariateTaylorCoeff_constSecond_dot f,
        hj,ite_false,smul_zero,map_zero,norm_zero]
      have hd : 0 ≤ δ := hδ.1.le
      have he : 0 ≤ η := hη.1.le
      positivity
  obtain ⟨ρ,hρ,hρ₁,hbound⟩ := paperScaledActualMixedDerivative_uniform_dot g L' r C K T hr
    hC hK hT D 0 (fun x y hx hy => (hTrue x y hx hy).2) hcoef'
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro p
  obtain ⟨M,hM,h⟩ := hbound p 0
  refine ⟨M,hM,?_⟩
  intro θ δ η hδ hdρ hη heρ x hx
  have hy : (0:ℝ) ∈ Ioo (-T) T := ⟨by linarith,by linarith⟩
  simpa only [iteratedDeriv_zero,hsmul,g]
    using h θ δ η hδ hdρ hη heρ x 0 hx hy

#print axioms ordinaryBivariateTaylorCoeff_constSecond_dot
#print axioms paperActualShiftedScaledLine_uniformDerivative_dot
end Wigner.SupplementPV.AnalyticWordControlDot
