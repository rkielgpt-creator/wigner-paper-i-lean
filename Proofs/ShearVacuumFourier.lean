module
public import ShearVacuumCompression
public import ShearKernel
public import ShearSchurData
@[expose] public section

/-! The reflection coordinate x = 2q − y makes the frequency
integral in the physical Weyl pairing a product of one-dimensional
Gaussian transforms. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Shear ShearSchur
open scoped Real ComplexConjugate
variable {b : ℝ} {s : ℂ} {d : ℕ}

def freq (b : ℝ) (s : ℂ) (t q y p : ℝ) :=
  gaussianPair s (b*s) t (q,p) * exp (-(I*(2*((y:ℂ)-q))*p))

theorem freq_integral (hb : 0 < b) (hs : 0 < s.re) (t q y : ℝ) :
    (∫ p, freq b s t q y p) = (2*π) * kernel b s t (2*q-y) y := by
  have hc : 0 < (b*s).re := by simp [mul_re]; positivity
  have he (p : ℝ) : freq b s t q y p =
      exp (-s * (q:ℂ)^2) * (exp (I * ((1-(t:ℂ)/2)*(2*q-y) - (1+(t:ℂ)/2)*y) * p)
        * exp (-(b*s) * (p:ℂ)^2)) := by
    rw [freq,gaussianPair,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,fourierIntegral_gaussian hc,kernel,prefactor]
  push_cast
  have hπ : (2*(π:ℂ)) ≠ 0 := by exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc (2*(π:ℂ)),mul_div_cancel₀ _ hπ, mul_left_comm,← exp_add]
  congr 2
  rw [← mul_assoc (4:ℂ) (b:ℂ) s]
  ring

theorem freq_tensor (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (q y : Xspace d) :
    (∫ p, symbol b s t (fun i => (q i,p i)) * packetPhase q p y) =
      (2*(π:ℂ))^d * tensor d (kernel b s t) (reflectAt q y) y := by
  let f (i : Fin d) := freq b s t (q i) (y i)
  have he (p : Xspace d) : symbol b s t (fun i => (q i,p i)) * packetPhase q p y =
      ∏ i, f i (p i) := by
    rw [symbol_prod,packetPhase,exp_sum,← Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod f]
  unfold f
  simp_rw [freq_integral hb hs,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rw [mul_pow]
  rfl

#print axioms freq_tensor
end Flandrin.ShearVacuum
