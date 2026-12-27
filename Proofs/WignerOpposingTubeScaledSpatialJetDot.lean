module
public import WignerOpposingTubeGaussianJetsDot
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The general actual derivative inequality needed in high-frequency
polar variables. The scale p appears to exactly the differentiation
order, and the quadratic spatial energy is absorbed in the true
Gaussian. These are real Fréchet derivatives on an open chart. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_jet_product {U:Set E} (hU:IsOpen U) {x:E} (hx:x∈U)
    {f g : E→ℝ} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (n:ℕ) {A B p:ℝ} (hA:0≤A) (hB:0≤B) (hp:0≤p)
    (hfj:∀ i≤n,‖iteratedFDeriv ℝ i f x‖≤A*p^i)
    (hgj:∀ i≤n,‖iteratedFDeriv ℝ i g x‖≤B*p^i) :
    ‖iteratedFDeriv ℝ n (fun y=>f y*g y) x‖≤A*B*(2*p)^n := by
  have hwithin (u:E→ℝ) (hu:ContDiffOn ℝ ∞ u U) (i:ℕ) :
      iteratedFDerivWithin ℝ i u U x=iteratedFDeriv ℝ i u x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hu.of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have h:=norm_iteratedFDerivWithin_mul_le (𝕜:=ℝ) (n:=n)
    hf hg hU.uniqueDiffOn hx (by simp)
  rw [hwithin _ (hf.mul hg)] at h
  simp_rw [hwithin f hf,hwithin g hg] at h
  calc
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*‖iteratedFDeriv ℝ i f x‖*
        ‖iteratedFDeriv ℝ (n-i) g x‖ := h
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*(A*p^i)*(B*p^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i≤n := by simpa using hi
      have hAp : 0 ≤ A*p^i := mul_nonneg hA (pow_nonneg hp i)
      have hBp : 0 ≤ B*p^(n-i) := mul_nonneg hB (pow_nonneg hp (n-i))
      have hfg : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤
          (A*p^i)*(B*p^(n-i)) :=
        mul_le_mul (hfj i hin) (hgj _ (Nat.sub_le _ _)) (norm_nonneg _) hAp
      calc
        _ = (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖) *
            (n.choose i:ℝ) := by ring
        _ ≤ ((A*p^i)*(B*p^(n-i)))*(n.choose i:ℝ) :=
          mul_le_mul hfg (le_refl _) (Nat.cast_nonneg _) (mul_nonneg hAp hBp)
        _ = _ := by ring
    _ = ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*(A*B*p^n) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i≤n := by simpa using hi
      rw [show (n.choose i:ℝ)*(A*p^i)*(B*p^(n-i))=
            (n.choose i:ℝ)*(A*B*(p^i*p^(n-i))) by ring,
        ←pow_add,Nat.add_sub_of_le hin]
    _ = _ := by
      rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_two,mul_pow]
      ring

/-- A normalized scalar coefficient times two coordinate factors.
Coordinate jets carry one sqrt-energy each, so the complete quadratic
term carries 1+Q rather than the square of that quantity. -/
theorem scaled_quadratic_term_jets {U:Set E} (hU:IsOpen U)
    {x:E} (hx:x∈U) {a u v:E→ℝ}
    (ha:ContDiffOn ℝ ∞ a U) (hu:ContDiffOn ℝ ∞ u U) (hv:ContDiffOn ℝ ∞ v U)
    (n:ℕ) {A p Q:ℝ} (hA:0≤A) (hp:0≤p) (hQ:0≤Q)
    (hjA:∀ i≤n,‖iteratedFDeriv ℝ i a x‖≤A*p^i)
    (hjU:∀ i≤n,‖iteratedFDeriv ℝ i u x‖≤A*Real.sqrt (1+Q)*p^i)
    (hjV:∀ i≤n,‖iteratedFDeriv ℝ i v x‖≤A*Real.sqrt (1+Q)*p^i) :
    ‖iteratedFDeriv ℝ n (fun y=>a y*(u y*v y)) x‖≤
      (A^3*3^n)*(1+Q)*p^n := by
  have hwithin (f:E→ℝ) (hf:ContDiffOn ℝ ∞ f U) (i:ℕ) :
      iteratedFDerivWithin ℝ i f U x=iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have h:=norm_iteratedFDerivWithin_mul_le (𝕜:=ℝ) (n:=n)
    ha (hu.mul hv) hU.uniqueDiffOn hx (by simp)
  rw [hwithin _ (ha.mul (hu.mul hv))] at h
  simp_rw [hwithin a ha,hwithin _ (hu.mul hv)] at h
  have hUV (i : ℕ) (hi:i≤n) :
      ‖iteratedFDeriv ℝ i (fun y=>u y*v y) x‖≤A^2*(1+Q)*(2*p)^i := by
    have hh:=scaled_jet_product hU hx hu hv i (by positivity : 0≤A*√(1+Q))
      (by positivity : 0≤A*√(1+Q)) hp (fun j hj=>hjU j (hj.trans hi))
      (fun j hj=>hjV j (hj.trans hi))
    convert hh using 1
    rw [show A*√(1+Q)*(A*√(1+Q))=A^2*(√(1+Q))^2 by ring,
      Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*
        ‖iteratedFDeriv ℝ (n-i) (fun y=>u y*v y) x‖ := h
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*(A*p^i)*
          (A^2*(1+Q)*(2*p)^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin:i≤n := by simpa using hi
      gcongr
      · exact hjA i hin
      · exact hUV _ (Nat.sub_le _ _)
    _ = ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*(p^i*(2*p)^(n-i))*(A^3*(1+Q)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [←Finset.sum_mul]
      have hpow := add_pow p (2*p) n
      -- add_pow gives precisely these same binomial factors, with
      -- their commutative order rearranged.
      have he : (∑ i∈Finset.range (n+1),(n.choose i:ℝ)*(p^i*(2*p)^(n-i)))=
          (p+2*p)^n := by
        rw [hpow]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he,show p+2*p=3*p by ring,mul_pow]
      ring

/-- Composition with actual complex exp when each positive jet of
the exponent has the permitted scale p to its differentiation order.
The lost factor is exactly p^n; half the same Gaussian survives. -/
theorem scaled_gaussian_jet_absorption {U:Set E} (hU:IsOpen U)
    {f:E→ℂ} (hf:ContDiffOn ℝ ∞ f U) {x:E} (hx:x∈U)
    (n:ℕ) {M c Q p:ℝ} (hM:1≤M) (hc:0<c) (hQ:0≤Q) (hp:1≤p)
    (hre:(f x).re≤ -c*Q)
    (hjet:∀ k:ℕ,1≤k→k≤n→‖iteratedFDeriv ℝ k f x‖≤M*(1+Q)*p^k) :
    ‖iteratedFDeriv ℝ n (fun y=>Complex.exp (f y)) x‖≤
      p^n*((n.factorial:ℝ)^2*M^n*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q) := by
  have hD:1≤M*(1+Q) := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hQ]
  have hwithin (k:ℕ):
      iteratedFDerivWithin ℝ k f U x=iteratedFDeriv ℝ k f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have heq:
      iteratedFDerivWithin ℝ n (fun y=>Complex.exp (f y)) U x=
        iteratedFDeriv ℝ n (fun y=>Complex.exp (f y)) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.cexp.of_le (by simp)).contDiffAt (hU.mem_nhds hx)) hx
  have h:=norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ)
    (g:=Complex.exp) (f:=f) (n:=n) (t:=Set.univ) (N:=∞)
    (C:=Real.exp ((f x).re)) (D:=M*(1+Q)*p)
    Complex.contDiff_exp.contDiffOn hf (by simp)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hx
    (fun i _ => by rw [iteratedFDerivWithin_univ,norm_cexp_iteratedFDeriv_real])
    (fun i hi hin=>by
      rw [hwithin i,mul_pow]
      have hpow : M*(1+Q) ≤ (M*(1+Q))^i := by
        simpa only [pow_one] using (pow_le_pow_right₀ hD hi)
      exact (hjet i hi hin).trans (mul_le_mul_of_nonneg_right hpow (by positivity)))
  change ‖iteratedFDerivWithin ℝ n (fun y=>Complex.exp (f y)) U x‖≤_ at h
  rw [heq] at h
  calc
    _ ≤ (n.factorial:ℝ)*Real.exp ((f x).re)*(M*(1+Q)*p)^n := h
    _ ≤ (n.factorial:ℝ)*Real.exp (-c*Q)*(M*(1+Q)*p)^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)) (by positivity)
    _ = (p^n*(n.factorial:ℝ)*M^n)*((1+Q)^n*Real.exp (-c*Q)) := by rw [mul_pow,mul_pow]; ring
    _ ≤ (p^n*(n.factorial:ℝ)*M^n)*
        (((n.factorial:ℝ)*(2/c)^n*Real.exp (c/2))*Real.exp (-(c/2)*Q)) :=
      mul_le_mul_of_nonneg_left (polynomial_gaussian_absorption n hc hQ) (by positivity)
    _ = _ := by ring

#print axioms scaled_jet_product
#print axioms scaled_quadratic_term_jets
#print axioms scaled_gaussian_jet_absorption

end Wigner.Opposing.Tube
