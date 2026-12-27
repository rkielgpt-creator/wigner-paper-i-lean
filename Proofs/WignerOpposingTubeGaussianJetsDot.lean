module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Polynomial absorption and uniform arbitrary-order derivatives of
the exact complex Gaussian residual on a compact coefficient chart.
This establishes the analytic differentiation step, not an assumed jet
bound for the amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

theorem norm_cexp_iteratedFDeriv_real (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖=Real.exp z.re := by
  have hc : ContDiffAt ℂ n Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜:=ℝ)]
  simp only [Function.comp_apply,ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,
    Complex.iter_deriv_exp,Complex.norm_exp]

/-- Exact elementary absorption of a fixed polynomial in the Gaussian
energy. The right hand exponential retains half of the damping. -/
theorem polynomial_gaussian_absorption (n : ℕ) {c Q : ℝ} (hc : 0<c)
    (hQ : 0≤Q) :
    (1+Q)^n*Real.exp (-c*Q) ≤
      ((n.factorial:ℝ)*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q) := by
  let d := c/2
  have hd : 0<d := by unfold d; positivity
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow := Real.pow_div_factorial_le_exp
    (x:=d*(1+Q)) (by positivity) n
  have hpow' := (div_le_iff₀ hf).mp hpow
  rw [mul_pow] at hpow'
  have hmul := mul_le_mul_of_nonneg_left hpow' (show 0≤d⁻¹^n by positivity)
  have he : d⁻¹^n*(d^n*(1+Q)^n)=(1+Q)^n := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, one_mul]
  rw [he] at hmul
  calc
    (1+Q)^n*Real.exp (-c*Q) ≤
        (d⁻¹^n*(Real.exp (d*(1+Q))*(n.factorial:ℝ)))*Real.exp (-c*Q) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (n.factorial:ℝ)*d⁻¹^n*(Real.exp (d*(1+Q))*Real.exp (-c*Q)) := by ring
    _ = ((n.factorial:ℝ)*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q) := by
      rw [show d⁻¹=2/c by unfold d; field_simp [hc.ne']]
      rw [← Real.exp_add,show d*(1+Q)+(-c*Q)=c/2+(-(c/2)*Q) by unfold d; ring,
        Real.exp_add]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of an open coefficient chart. Exact all-order composition
bound uses the real Fréchet derivative of complex exp, not formal jets. -/
theorem gaussian_jet_absorption {U : Set E} (hU : IsOpen U)
    {f : E→ℂ} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x∈U)
    (n : ℕ) {M c Q : ℝ} (hM : 1≤M) (hc : 0<c) (hQ : 0≤Q)
    (hre : (f x).re≤ -c*Q)
    (hjet : ∀ k : ℕ, 1≤k → k≤n → ‖iteratedFDeriv ℝ k f x‖≤M*(1+Q)) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (f y)) x‖ ≤
      ((n.factorial:ℝ)^2*M^n*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q) := by
  have hD : 1≤M*(1+Q) := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hQ]
  have hwithin (k : ℕ) :
      iteratedFDerivWithin ℝ k f U x=iteratedFDeriv ℝ k f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have heq :
      iteratedFDerivWithin ℝ n (fun y => Complex.exp (f y)) U x=
        iteratedFDeriv ℝ n (fun y => Complex.exp (f y)) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      (((hf.cexp).of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have hbound := norm_iteratedFDerivWithin_comp_le
    (𝕜:=ℝ) (g:=Complex.exp) (f:=f) (n:=n) (t:=Set.univ)
    (N:=∞) (C:=Real.exp ((f x).re)) (D:=M*(1+Q))
    Complex.contDiff_exp.contDiffOn hf (by simp)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hx
    (fun i _ => by rw [iteratedFDerivWithin_univ,norm_cexp_iteratedFDeriv_real])
    (fun i hi hin => by
      rw [hwithin i]
      exact (hjet i hi hin).trans (by
        conv_lhs => rw [←pow_one (M*(1+Q))]
        exact pow_le_pow_right₀ hD hi))
  change ‖iteratedFDerivWithin ℝ n (fun y => Complex.exp (f y)) U x‖≤_ at hbound
  rw [heq] at hbound
  calc
    _ ≤ (n.factorial:ℝ)*Real.exp ((f x).re)*(M*(1+Q))^n := hbound
    _ ≤ (n.factorial:ℝ)*Real.exp (-c*Q)*(M*(1+Q))^n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)) (by positivity)
    _ = ((n.factorial:ℝ)*M^n)*((1+Q)^n*Real.exp (-c*Q)) := by rw [mul_pow]; ring
    _ ≤ ((n.factorial:ℝ)*M^n)*
        (((n.factorial:ℝ)*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q)) :=
      mul_le_mul_of_nonneg_left (polynomial_gaussian_absorption n hc hQ) (by positivity)
    _ = _ := by ring

theorem scalar_coefficient_clm_bound (w : ℂ) :
    ‖(ContinuousLinearMap.id ℝ ℝ).smulRight w‖≤‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun t => ?_)
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,norm_smul]
  exact le_of_eq (mul_comm _ _)

private theorem compact_coeff_bound {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hsub : K⊆U) {f : E→ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈K, ‖iteratedFDeriv ℝ n f x‖≤C := by
  have hcont := hf.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hU.uniqueDiffOn
  have heq (x : E) (hx : x∈K) :
      iteratedFDerivWithin ℝ n f U x=iteratedFDeriv ℝ n f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds (hsub hx))) (hsub hx)
  have hcont' : ContinuousOn (iteratedFDeriv ℝ n f) K :=
    (hcont.mono hsub).congr (fun x hx => (heq x hx).symm)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hcont'
  exact ⟨|C|,abs_nonneg _,fun x hx => (hC x hx).trans (le_abs_self _)⟩

def coeffExponent {ι : Type*} [Fintype ι] (f : ι→E→ℝ)
    (w : ι→ℂ) : E→ℂ := fun x => ∑ i, f i x • w i

theorem coeffExponent_smooth {ι : Type*} [Fintype ι]
    {U : Set E} {f : ι→E→ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (w : ι→ℂ) : ContDiffOn ℝ ∞ (coeffExponent f w) U := by
  classical
  unfold coeffExponent
  exact ContDiffOn.sum (fun i _ => (hf i).smul contDiffOn_const)

/-- Uniform over all spatial weights satisfying the literal quadratic
energy bound. Compactness is used only for the actual coefficient
functions. Their finite derivative family is controlled by one M. -/
theorem compact_coefficient_gaussian_jets {ι : Type*} [Fintype ι]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hsub : K⊆U)
    {f : ι→E→ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (n : ℕ) {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, 0<C ∧ ∀ (w : ι→ℂ) (Q : ℝ), ∀ x ∈ K,
      0≤Q → (∀ i, ‖w i‖≤1+Q) →
      (coeffExponent f w x).re≤ -c*Q →
      ‖iteratedFDeriv ℝ n (fun y => Complex.exp (coeffExponent f w y)) x‖≤
        C*Real.exp (-(c/2)*Q) := by
  classical
  have hex (i : ι×Fin (n+1)) : ∃ C : ℝ, 0≤C ∧
      ∀ x∈K, ‖iteratedFDeriv ℝ (i.2:ℕ) (f i.1) x‖≤C :=
    compact_coeff_bound hK hU hsub (hf i.1) i.2
  choose B hB hBjet using hex
  let A := 1+∑ i : ι×Fin (n+1), B i
  have hA : 1≤A := by
    unfold A
    linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hB i)]
  let M := 1+(Fintype.card ι:ℝ)*A
  have hM : 1≤M := by unfold M; nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (zero_le_one.trans hA)]
  refine ⟨(n.factorial:ℝ)^2*M^n*(2/c)^n*Real.exp (c/2),by positivity,?_⟩
  intro w Q x hx hQ hw hre
  apply gaussian_jet_absorption hU (coeffExponent_smooth hf w) (hsub hx) n hM hc hQ hre
  intro k hk hkn
  have hp (i : ι) : ContDiffAt ℝ k (fun y => f i y • w i) x :=
    (((hf i).smul contDiffOn_const).of_le (by simp)).contDiffAt (hU.mem_nhds (hsub hx))
  have hj (i : ι) : ‖iteratedFDeriv ℝ k (f i) x‖≤A := by
    let j : ι×Fin (n+1) := (i,⟨k,by omega⟩)
    exact (hBjet j x hx).trans (by
      have hh := Finset.single_le_sum
        (f:=B) (fun j (_ : j ∈ (Finset.univ : Finset (ι×Fin (n+1)))) => hB j)
        (Finset.mem_univ j)
      unfold A
      linarith)
  have hj' (i : ι) :
      ‖iteratedFDeriv ℝ k (fun y => f i y • w i) x‖≤A*(1+Q) := by
    let L : ℝ→L[ℝ]ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (w i)
    have hfi : ContDiffAt ℝ ∞ (f i) x := (hf i).contDiffAt (hU.mem_nhds (hsub hx))
    have hh := L.norm_iteratedFDeriv_comp_left (n:=k) hfi (by simp)
    change ‖iteratedFDeriv ℝ k (fun y => f i y • w i) x‖≤_ at hh
    calc
      _ ≤ ‖L‖*‖iteratedFDeriv ℝ k (f i) x‖ := hh
      _ ≤ (1+Q)*A := by
        gcongr
        exact (scalar_coefficient_clm_bound (w i)).trans (hw i)
        exact hj i
      _ = _ := mul_comm _ _
  unfold coeffExponent
  rw [iteratedFDeriv_fun_sum_apply (u:=Finset.univ) (fun i _ => hp i)]
  calc
    _ ≤ ∑ i : ι, ‖iteratedFDeriv ℝ k (fun y => f i y • w i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, A*(1+Q) := Finset.sum_le_sum (fun i _ => hj' i)
    _ = (Fintype.card ι:ℝ)*A*(1+Q) := by simp [mul_assoc]
    _ ≤ M*(1+Q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold M
      linarith

#print axioms norm_cexp_iteratedFDeriv_real
#print axioms polynomial_gaussian_absorption
#print axioms gaussian_jet_absorption
#print axioms compact_coefficient_gaussian_jets

end Wigner.Opposing.Tube
