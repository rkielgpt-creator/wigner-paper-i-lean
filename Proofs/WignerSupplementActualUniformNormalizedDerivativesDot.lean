module
public import WignerSupplementActualMixedPowerDerivativesDot
public import WignerSupplementUniformAnalyticTailDot

@[expose] public section

/-! Uniform anisotropic normalized *actual* mixed derivatives
from the literal absolute Taylor expansion and the finite-degree
coordinate-tail estimate. The operator/coordinate frame may vary
arbitrarily with both scales. One radius is selected before every
derivative order and every frame. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem paperPowerMonomial_abs_bound_dot (n p : ℕ) (T x : ℝ)
    (hT : 1 ≤ T) (hx : |x| ≤ T) :
    |paperPowerMonomialDerivativeDot n p x| ≤ ((n:ℝ)+1)^p*T^n := by
  have hD : (n.descFactorial p:ℝ) ≤ (n:ℝ)^p := by
    exact_mod_cast Nat.descFactorial_le_pow n p
  have hD' : (n.descFactorial p:ℝ) ≤ ((n:ℝ)+1)^p := hD.trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hP : |x|^(n-p) ≤ T^n :=
    (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hT (Nat.sub_le _ _))
  unfold paperPowerMonomialDerivativeDot
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.descFactorial p:ℝ)),abs_pow]
  exact mul_le_mul hD' hP (by positivity) (by positivity)

theorem paperMixedPowerTerm_weighted_norm_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : ℕ×ℕ → E)
    (T : ℝ) (hT : 1 ≤ T) (p q : ℕ) (k : ℕ×ℕ) (x y : ℝ)
    (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    ‖paperMixedPowerTermDot a p q k x y‖ ≤
      ((k.1:ℝ)+1)^p*((k.2:ℝ)+1)^q*T^(k.1+k.2)*‖a k‖ := by
  have hx' := paperPowerMonomial_abs_bound_dot k.1 p T x hT (abs_lt.mpr hx).le
  have hy' := paperPowerMonomial_abs_bound_dot k.2 q T y hT (abs_lt.mpr hy).le
  unfold paperMixedPowerTermDot
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (((k.1:ℝ)+1)^p*T^k.1 * (((k.2:ℝ)+1)^q*T^k.2))*‖a k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hx' hy' (abs_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [pow_add]; ring

/-- A single summable majorant for each mixed derivative order,
uniform over both small positive scales and every normalized
coefficient array satisfying the actual finite-degree tail bound. -/
theorem paperScaledMixedPower_uniformMajor_dot
    (D₁ D₂ : ℕ) (C K T : ℝ) (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ p q : ℕ,
      ∃ u : ℕ×ℕ → ℝ, Summable u ∧ (∀ k, 0 ≤ u k) ∧
      ∀ δ η : ℝ, 0 < δ → δ ≤ σ → 0 < η → η ≤ σ →
        ∀ a : ℕ×ℕ → E,
          (∀ i j : ℕ, ‖a (i,j)‖ ≤ C*K^(i+j)*δ^(i-D₁)*η^(j-D₂)) →
          ∀ k : ℕ×ℕ, ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
            ‖paperMixedPowerTermDot a p q k x y‖ ≤ u k := by
  let L := K*T
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hK hT
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let σ := 1/(2*L)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := by
    dsimp [σ]
    apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
    linarith
  refine ⟨σ,hσ,hσ₁,?_⟩
  intro p q
  let X := analyticScaledTailMajorDot D₁ p L
  let Y := analyticScaledTailMajorDot D₂ q L
  have hX : ∀ n, 0 ≤ X n := analyticScaledTailMajor_nonneg_dot D₁ p L hL'
  have hY : ∀ n, 0 ≤ Y n := analyticScaledTailMajor_nonneg_dot D₂ q L hL'
  have hsX : Summable X := analyticScaledTailMajor_summable_dot D₁ p L hL
  have hsY : Summable Y := analyticScaledTailMajor_summable_dot D₂ q L hL
  let u : ℕ×ℕ → ℝ := fun k => C*(X k.1*Y k.2)
  refine ⟨u,(hsX.mul_of_nonneg hsY hX hY).mul_left C,
    fun k => mul_nonneg hC (mul_nonneg (hX k.1) (hY k.2)),?_⟩
  intro δ η hδ hdσ hη heσ a ha k x y hx hy
  have hd := pow_le_pow_left₀ hδ.le hdσ (k.1-D₁)
  have he := pow_le_pow_left₀ hη.le heσ (k.2-D₂)
  have ht : 0 ≤ ((k.1:ℝ)+1)^p*((k.2:ℝ)+1)^q*T^(k.1+k.2) := by positivity
  calc
    _ ≤ ((k.1:ℝ)+1)^p*((k.2:ℝ)+1)^q*T^(k.1+k.2)*‖a k‖ :=
      paperMixedPowerTerm_weighted_norm_dot a T hT p q k x y hx hy
    _ ≤ (((k.1:ℝ)+1)^p*((k.2:ℝ)+1)^q*T^(k.1+k.2))*
        (C*K^(k.1+k.2)*δ^(k.1-D₁)*η^(k.2-D₂)) :=
      mul_le_mul_of_nonneg_left (ha k.1 k.2) ht
    _ ≤ (((k.1:ℝ)+1)^p*((k.2:ℝ)+1)^q*T^(k.1+k.2))*
        (C*K^(k.1+k.2)*σ^(k.1-D₁)*σ^(k.2-D₂)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
          he (by positivity) (by positivity)) ht
    _ = u k := by dsimp only [u,X,Y,analyticScaledTailMajorDot,σ,L]; simp only [mul_pow,pow_add]; ring

/-- The normalization may depend on an arbitrary frame parameter
and both scales. Only the actual degree-controlled original
Taylor coefficients are required. -/
def paperScaledTaylorCoordinateDot {Θ : Type*} (f : ℝ → ℝ → E)
    (L : Θ → ℝ → ℝ → E →L[ℝ] F) (θ : Θ) (δ η : ℝ) (k : ℕ×ℕ) : F :=
  L θ δ η ((δ^k.1*η^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2)

/-- Apply the actual normalized coordinate map to the genuine
unconditional Taylor series. This is a literal physical function
equality, not a new definition of the normalized body. -/
theorem paperScaledTaylorCoordinate_eq_series_dot
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Θ : Type*} (f : ℝ → ℝ → E)
    (L : Θ → ℝ → ℝ → E →L[ℝ] F) (θ : Θ) (δ η x y : ℝ)
    (hf : HasSum (fun k : ℕ×ℕ => ((δ*x)^k.1*(η*y)^k.2) •
      ordinaryBivariateTaylorCoeffDot f k.1 k.2) (f (δ*x) (η*y))) :
    L θ δ η (f (δ*x) (η*y)) =
      paperMixedPowerSeriesDot (paperScaledTaylorCoordinateDot f L θ δ η) 0 0 x y := by
  have h := (L θ δ η).hasSum hf
  have he (k : ℕ×ℕ) :
      L θ δ η (((δ*x)^k.1*(η*y)^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2) =
        paperMixedPowerTermDot (paperScaledTaylorCoordinateDot f L θ δ η) 0 0 k x y := by
    simp only [paperMixedPowerTerm_zeroOrders_dot,paperScaledTaylorCoordinateDot,map_smul,smul_smul]
    congr 1
    rw [mul_pow,mul_pow]
    ring
  simpa only [he,paperMixedPowerSeriesDot] using h.tsum_eq.symm

/-- One common small scale radius and a uniform bound for each
actual finite iterated x then y derivative, independently of the
two scales and arbitrary varying coordinate frame. This is the
analytic derivative bound used in the eventual group-word
Jacobian/TV smoothing route; that later bound is not asserted. -/
theorem paperScaledActualMixedDerivative_uniform_dot {Θ : Type*}
    (f : ℝ → ℝ → E) (L : Θ → ℝ → ℝ → E →L[ℝ] F)
    (r C K T : ℝ) (hr : 0 < r) (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (D₁ D₂ : ℕ)
    (hf : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      HasSum (fun k : ℕ×ℕ => (x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2) (f x y))
    (hcoef : ∀ θ : Θ, ∀ δ η : ℝ, δ ∈ Ioc 0 1 → η ∈ Ioc 0 1 →
      ∀ i j : ℕ, ‖paperScaledTaylorCoordinateDot f L θ δ η (i,j)‖ ≤
        C*K^(i+j)*δ^(i-D₁)*η^(j-D₂)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p q : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ : Θ, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
          ‖iteratedDeriv q (fun t => iteratedDeriv p
            (fun z => L θ δ η (f (δ*z) (η*t))) x) y‖ ≤ M := by
  obtain ⟨σ,hσ,hσ₁,hU⟩ := paperScaledMixedPower_uniformMajor_dot (E:=F)
    D₁ D₂ C K T hC hK hT
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let ρ := min σ (r/T)
  have hρ : 0 < ρ := lt_min hσ (div_pos hr hT')
  have hρσ : ρ ≤ σ := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := hρσ.trans hσ₁
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro p q
  obtain ⟨u,hu,hu₀,hpu⟩ := hU p q
  refine ⟨∑' k, u k,tsum_nonneg hu₀,?_⟩
  intro θ δ η hδ hdρ hη heρ x y hx hy
  let a := paperScaledTaylorCoordinateDot f L θ δ η
  have ha (i j : ℕ) : ‖a (i,j)‖ ≤ C*K^(i+j)*δ^(i-D₁)*η^(j-D₂) :=
    hcoef θ δ η ⟨hδ,hdρ.trans hρ₁⟩ ⟨hη,heρ.trans hρ₁⟩ i j
  have hdσ := hdρ.trans hρσ
  have heσ := heρ.trans hρσ
  have hMajor : paperMixedPowerSeriesMajorDot a T := by
    intro p' q'
    obtain ⟨v,hv,_,hV⟩ := hU p' q'
    exact ⟨v,hv,hV δ η hδ hdσ hη heσ a ha⟩
  let g := fun z t => L θ δ η (f (δ*z) (η*t))
  have hg (z t : ℝ) (hz : z ∈ Ioo (-T) T) (ht : t ∈ Ioo (-T) T) :
      g z t = paperMixedPowerSeriesDot a 0 0 z t := by
    have hδr : δ*T ≤ r := (le_div_iff₀ hT').mp (hdρ.trans (min_le_right _ _))
    have hηr : η*T ≤ r := (le_div_iff₀ hT').mp (heρ.trans (min_le_right _ _))
    have hz' : |δ*z| ≤ r := by
      rw [abs_mul,abs_of_nonneg hδ.le]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hz).le hδ.le).trans hδr
    have ht' : |η*t| ≤ r := by
      rw [abs_mul,abs_of_nonneg hη.le]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le hη.le).trans hηr
    exact paperScaledTaylorCoordinate_eq_series_dot f L θ δ η z t (hf _ _ hz' ht')
  change ‖iteratedDeriv q (fun t => iteratedDeriv p (fun z => g z t) x) y‖ ≤ _
  rw [paperMixedPowerSeries_actualMixedDerivative_dot g a T hMajor hg p q x y hx hy]
  exact tsum_of_norm_bounded hu.hasSum (fun k => hpu δ η hδ hdσ hη heσ a ha k x y hx hy)

#print axioms paperPowerMonomial_abs_bound_dot
#print axioms paperMixedPowerTerm_weighted_norm_dot
#print axioms paperScaledMixedPower_uniformMajor_dot
#print axioms paperScaledTaylorCoordinate_eq_series_dot
#print axioms paperScaledActualMixedDerivative_uniform_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot
open Set
open scoped Matrix.Norms.Operator

/-- Literal actual symmetric matrix body's uniform normalized
mixed derivative bounds, once the finite maximum-frame
coordinate-tail theorem is applied to its pure-bracket Taylor
coefficients. No rank, scalar Radon estimate or intrinsic group
theorem is assumed in this analytic receiver. -/
theorem paperActualSymmetricMatrixBody_uniformNormalizedMixedDerivative_dot
    {d : ℕ} {Θ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X Y : ℝ → Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1)
    (L : Θ → ℝ → ℝ → Mat d →L[ℝ] F)
    (C K T : ℝ) (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 1 ≤ T) (D₁ D₂ : ℕ)
    (hcoef : ∀ θ : Θ, ∀ δ η : ℝ, δ ∈ Ioc 0 1 → η ∈ Ioc 0 1 →
      ∀ i j : ℕ,
        ‖paperScaledTaylorCoordinateDot (paperActualSymmetricMatrixBodyDot X Y) L θ δ η (i,j)‖ ≤
          C*K^(i+j)*δ^(i-D₁)*η^(j-D₂)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p q : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ : Θ, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
          ‖iteratedDeriv q (fun t => iteratedDeriv p
            (fun z => L θ δ η (paperActualSymmetricMatrixBodyDot X Y (δ*z) (η*t))) x) y‖ ≤ M := by
  obtain ⟨r,hr,hf⟩ := paperActualSymmetricMatrixBody_hasSum_abs_dot X Y hX hY hX₀ hY₀
  exact paperScaledActualMixedDerivative_uniform_dot _ L r C K T hr hC hK hT D₁ D₂
    (fun x y hx hy => (hf x y hx hy).2) hcoef

#print axioms paperActualSymmetricMatrixBody_uniformNormalizedMixedDerivative_dot
end Flandrin.Graph
