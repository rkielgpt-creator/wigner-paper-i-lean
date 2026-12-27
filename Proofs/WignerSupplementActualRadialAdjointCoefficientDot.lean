module
public import WignerSupplementOrdinaryTaylorCoefficientDot
public import WignerSupplementSymmetricRadialAdjointRecurrenceDot
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

@[expose] public section

/-! Extract the exact ordinary power-series coefficient ODE
and two-variable symmetric-body coefficient formula from actual
smooth Banach-valued functions satisfying the radial differential
identity near zero. There is no assumption of an arbitrary
formal sequence satisfying the recursion at the final theorem.
The intrinsic analytic Lie-group differential identity is
still a separate geometric obligation for a general group. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary coefficient convolution for actual continuous
linear map application with a varying vector. -/
theorem ordinaryTaylorCoeff_clm_apply_dot (A : ℝ → E →L[ℝ] E) (f : ℝ → E)
    (n : ℕ) (hA : ContDiffAt ℝ ∞ A 0) (hf : ContDiffAt ℝ ∞ f 0) :
    ordinaryTaylorCoeffDot (fun t => A t (f t)) n =
      ∑ k ∈ range (n+1), ordinaryTaylorCoeffDot A k (ordinaryTaylorCoeffDot f (n-k)) := by
  let : IsBoundedSMul (E →L[ℝ] E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v => A.le_opNorm v)
  let : IsScalarTower ℝ (E →L[ℝ] E) E := ⟨fun _ _ _ => rfl⟩
  have h : iteratedDeriv n (fun t => A t (f t)) 0 =
      ∑ k ∈ range (n+1), n.choose k • iteratedDeriv k A 0 (iteratedDeriv (n-k) f 0) := by
    change iteratedDeriv n (A • f) 0 =
      ∑ k ∈ range (n+1), n.choose k • iteratedDeriv k A 0 • iteratedDeriv (n-k) f 0
    simpa only [iteratedDerivWithin_univ] using
      (iteratedDerivWithin_smul (hx:=Set.mem_univ (0:ℝ)) (h:=uniqueDiffOn_univ)
        (hA.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffWithinAt
        (hf.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
  unfold ordinaryTaylorCoeffDot
  rw [h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  calc
    _ = ((n.factorial:ℝ)⁻¹*(n.choose k:ℝ)) •
          (iteratedDeriv k A 0 (iteratedDeriv (n-k) f 0)) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    _ = ((k.factorial:ℝ)⁻¹*((n-k).factorial:ℝ)⁻¹) •
          (iteratedDeriv k A 0 (iteratedDeriv (n-k) f 0)) := by
      rw [paperFactorialChoose_inverse_dot n k hk']
    _ = _ := by rw [smul_apply,map_smul,smul_smul]

theorem ordinaryTaylorCoeff_const_dot (v : E) (n : ℕ) :
    ordinaryTaylorCoeffDot (fun _ : ℝ => v) n = if n = 0 then v else 0 := by
  cases n <;> simp [ordinaryTaylorCoeffDot,iteratedDeriv_const]

/-- Forget the continuity on the actual continuous bilinear
bracket, without changing its evaluation. -/
def forgetContinuousBracketDot (ad : E →L[ℝ] E →L[ℝ] E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  { toFun := fun v => (ad v).toLinearMap
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro r x; ext y; simp }

theorem forgetContinuousBracket_apply_dot (ad : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    forgetContinuousBracketDot ad v w = ad v w := rfl

/-- Actual local ODE t A'(t)=-ad(L(t))∘A(t) implies the exact
ordinary-coefficient recurrence, with no separate coefficient
hypothesis. All derivatives are of the actual smooth curves. -/
theorem formalRadialAdjoint_of_actual_ode_dot
    (ad : E →L[ℝ] E →L[ℝ] E) (L : ℝ → E) (A : ℝ → E →L[ℝ] E)
    (hL : ContDiffAt ℝ ∞ L 0) (hA : ContDiffAt ℝ ∞ A 0)
    (hL₀ : L 0 = 0) (hA₀ : A 0 = ContinuousLinearMap.id ℝ E)
    (hODE : (fun t => t • deriv A t) =ᶠ[𝓝 (0:ℝ)] (fun t => -(ad (L t) * A t))) :
    FormalRadialAdjointDot (forgetContinuousBracketDot ad)
      (ordinaryTaylorCoeffDot L) (fun n => (ordinaryTaylorCoeffDot A n).toLinearMap) := by
  refine ⟨by simpa only [ordinaryTaylorCoeff_zero_dot] using hL₀,?_,?_⟩
  · intro v
    change ordinaryTaylorCoeffDot A 0 v = v
    rw [ordinaryTaylorCoeff_zero_dot,hA₀,ContinuousLinearMap.id_apply]
  intro n v
  have hAd : ContDiffAt ℝ ∞ (fun t => ad (L t)) 0 := ad.contDiff.contDiffAt.comp 0 hL
  have h := ordinaryTaylorCoeff_congr_dot hODE n
  rw [ordinaryTaylorCoeff_radial_dot A n hA,
    ordinaryTaylorCoeff_neg_dot,ordinaryTaylorCoeff_mul_dot (fun t => ad (L t)) A n hAd hA] at h
  simp_rw [ordinaryTaylorCoeff_clm_comp_dot ad L _ hL] at h
  have hv := congrArg (fun F : E →L[ℝ] E => F v) h
  simpa only [smul_apply,neg_apply,
    sum_apply,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,forgetContinuousBracket_apply_dot] using hv

/-- Actual iterated coordinate Taylor coefficient, using ordinary
coefficients in x first and then in y. -/
def ordinaryBivariateTaylorCoeffDot (f : ℝ → ℝ → E) (i j : ℕ) : E :=
  ordinaryTaylorCoeffDot (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) j

/-- The actual symmetric-product body identity, in terms of the
two left radial logarithmic derivatives and adjoint curves. -/
def actualSymmetricRadialBodyDot (LX LY : ℝ → E) (AX AY : ℝ → E →L[ℝ] E) (x y : ℝ) : E :=
  AY y (AX x (LY y)) + AY y (LX x) + LY y

/-- Extract the actual mixed coefficient, with the precise order
A_Y A_X L_Y + A_Y L_X + L_Y. Note the pure second-axis term
does not equal the half-curve coefficient without lower terms. -/
theorem actualSymmetricRadialBody_coeff_dot
    (LX LY : ℝ → E) (AX AY : ℝ → E →L[ℝ] E)
    (hLX : ContDiffAt ℝ ∞ LX 0) (hLY : ContDiffAt ℝ ∞ LY 0)
    (hAX : ContDiffAt ℝ ∞ AX 0) (hAY : ContDiffAt ℝ ∞ AY 0)
    (i j : ℕ) :
    ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot LX LY AX AY) i j =
      symmetricRadialBodyCoeffDot (ordinaryTaylorCoeffDot LX) (ordinaryTaylorCoeffDot LY)
        (fun n => (ordinaryTaylorCoeffDot AX n).toLinearMap)
        (fun n => (ordinaryTaylorCoeffDot AY n).toLinearMap) i j := by
  let x := ordinaryTaylorCoeffDot LX i
  let Q := ordinaryTaylorCoeffDot AX i
  have hx (y : ℝ) :
      ordinaryTaylorCoeffDot (fun t => actualSymmetricRadialBodyDot LX LY AX AY t y) i =
      AY y (Q (LY y)) + AY y x + (if i = 0 then LY y else 0) := by
    have hf : ContDiffAt ℝ ∞ (fun t => AX t (LY y)) 0 :=
      (ContinuousLinearMap.apply ℝ E (LY y)).contDiff.contDiffAt.comp 0 hAX
    have h₁ : ContDiffAt ℝ ∞ (fun t => AY y (AX t (LY y))) 0 :=
      (AY y).contDiff.contDiffAt.comp 0 hf
    have h₂ : ContDiffAt ℝ ∞ (fun t => AY y (LX t)) 0 :=
      (AY y).contDiff.contDiffAt.comp 0 hLX
    have hAXeval : ordinaryTaylorCoeffDot (fun t => AX t (LY y)) i =
        (ordinaryTaylorCoeffDot AX i) (LY y) := by
      simpa only [ContinuousLinearMap.apply_apply] using
        (ordinaryTaylorCoeff_clm_comp_dot (ContinuousLinearMap.apply ℝ E (LY y)) AX i hAX)
    unfold actualSymmetricRadialBodyDot
    rw [ordinaryTaylorCoeff_add_dot _ _ i (h₁.add h₂) contDiffAt_const,
      ordinaryTaylorCoeff_add_dot _ _ i h₁ h₂,
      ordinaryTaylorCoeff_clm_comp_dot (AY y) _ i hf,
      hAXeval,
      ordinaryTaylorCoeff_clm_comp_dot (AY y) LX i hLX,
      ordinaryTaylorCoeff_const_dot]
  have he : (fun y => ordinaryTaylorCoeffDot (fun t => actualSymmetricRadialBodyDot LX LY AX AY t y) i) =
      fun y => AY y (Q (LY y)) + AY y x + (if i = 0 then LY y else 0) := funext hx
  have hQL : ContDiffAt ℝ ∞ (fun y => Q (LY y)) 0 := Q.contDiff.contDiffAt.comp 0 hLY
  have h₁ : ContDiffAt ℝ ∞ (fun y => AY y (Q (LY y))) 0 := hAY.clm_apply hQL
  have h₂ : ContDiffAt ℝ ∞ (fun y => AY y x) 0 := hAY.clm_apply contDiffAt_const
  have h₃ : ContDiffAt ℝ ∞ (fun y => if i = 0 then LY y else 0) 0 := by
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact hLY
    · simp only [hi,ite_false]
      exact contDiffAt_const
  have hAYeval : ordinaryTaylorCoeffDot (fun y => AY y x) j =
      (ordinaryTaylorCoeffDot AY j) x := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ordinaryTaylorCoeff_clm_comp_dot (ContinuousLinearMap.apply ℝ E x) AY j hAY)
  unfold ordinaryBivariateTaylorCoeffDot
  rw [he,ordinaryTaylorCoeff_add_dot _ _ j (h₁.add h₂) h₃,ordinaryTaylorCoeff_add_dot _ _ j h₁ h₂,
    ordinaryTaylorCoeff_clm_apply_dot AY _ j hAY hQL,
    hAYeval]
  simp_rw [ordinaryTaylorCoeff_clm_comp_dot Q LY _ hLY]
  have hIf : ordinaryTaylorCoeffDot (fun y => if i = 0 then LY y else 0) j =
      if i = 0 then ordinaryTaylorCoeffDot LY j else 0 := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi,ordinaryTaylorCoeff_const_dot]
  rw [hIf]
  rfl

/-- Actual differential identities imply exact homogeneous bracket
control of each literal mixed Taylor coefficient of the symmetric
product body, with no separate formal-series hypothesis. -/
theorem actualSymmetricRadialBody_pure_bracket_control_dot
    (ad : E →L[ℝ] E →L[ℝ] E)
    (LX LY : ℝ → E) (AX AY : ℝ → E →L[ℝ] E)
    (hLX : ContDiffAt ℝ ∞ LX 0) (hLY : ContDiffAt ℝ ∞ LY 0)
    (hAX : ContDiffAt ℝ ∞ AX 0) (hAY : ContDiffAt ℝ ∞ AY 0)
    (hLX₀ : LX 0 = 0) (hLY₀ : LY 0 = 0)
    (hAX₀ : AX 0 = ContinuousLinearMap.id ℝ E) (hAY₀ : AY 0 = ContinuousLinearMap.id ℝ E)
    (hXODE : (fun t => t • deriv AX t) =ᶠ[𝓝 (0:ℝ)] (fun t => -(ad (LX t) * AX t)))
    (hYODE : (fun t => t • deriv AY t) =ᶠ[𝓝 (0:ℝ)] (fun t => -(ad (LY t) * AY t)))
    (i j : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot LX LY AX AY)
    W i j ∈ pureBracketGradeDot (forgetContinuousBracketDot ad)
      (fun n => W n 0) (fun n => W 0 n) (i,j) := by
  let Lx := ordinaryTaylorCoeffDot LX
  let Ly := ordinaryTaylorCoeffDot LY
  let Ax := fun n => (ordinaryTaylorCoeffDot AX n).toLinearMap
  let Ay := fun n => (ordinaryTaylorCoeffDot AY n).toLinearMap
  have hX : FormalRadialAdjointDot (forgetContinuousBracketDot ad) Lx Ax :=
    formalRadialAdjoint_of_actual_ode_dot ad LX AX hLX hAX hLX₀ hAX₀ hXODE
  have hY : FormalRadialAdjointDot (forgetContinuousBracketDot ad) Ly Ay :=
    formalRadialAdjoint_of_actual_ode_dot ad LY AY hLY hAY hLY₀ hAY₀ hYODE
  have hEq : ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot LX LY AX AY) =
      symmetricRadialBodyCoeffDot Lx Ly Ax Ay := by
    funext i j
    exact actualSymmetricRadialBody_coeff_dot LX LY AX AY hLX hLY hAX hAY i j
  dsimp only
  rw [hEq]
  exact symmetricRadialBody_pure_bracket_control_dot _ Lx Ly Ax Ay hX hY i j

#print axioms ordinaryTaylorCoeff_clm_apply_dot
#print axioms forgetContinuousBracket_apply_dot
#print axioms formalRadialAdjoint_of_actual_ode_dot
#print axioms actualSymmetricRadialBody_coeff_dot
#print axioms actualSymmetricRadialBody_pure_bracket_control_dot
end Wigner.SupplementPV.AnalyticWordControlDot
