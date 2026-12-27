module
public import WignerPacket
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section
def packetTensor {n : ℕ} (f : Fin n → ℝ → ℂ) (x : Fin n → ℝ) : ℂ := ∏ i, f i (x i)
/-- The actual multidimensional cross-Wigner integral with angular frequencies;
the product Lebesgue measure is the canonical coordinate-space measure. -/
def wignerN {n : ℕ} (f g : (Fin n → ℝ) → ℂ) (q p : Fin n → ℝ) : ℂ :=
    (1/(2*(Real.pi:ℂ)))^n * ∫ u : Fin n → ℝ,
      Complex.exp (∑ i, -(I*(u i)*(p i))) *
      f (fun i => q i+u i/2) * conj (g (fun i => q i-u i/2))
      ∂Measure.pi (fun _ : Fin n => (volume:Measure ℝ))
theorem wignerN_product {n : ℕ} (f g : Fin n → ℝ → ℂ) (q p : Fin n → ℝ) :
    wignerN (packetTensor f) (packetTensor g) q p = ∏ i, wigner1 (f i) (g i) (q i) (p i) := by
  unfold wignerN wigner1 packetTensor
  have h (u : Fin n → ℝ) :
      Complex.exp (∑ i, -(I*(u i)*(p i))) * (∏ i, f i (q i+u i/2)) *
      conj (∏ i, g i (q i-u i/2)) =
      ∏ i, (Complex.exp (-(I*(u i)*(p i)))*f i (q i+u i/2)*conj (g i (q i-u i/2))) := by
    rw [Complex.exp_sum Finset.univ (fun i => -(I*(u i)*(p i)))]
    simp only [Finset.prod_mul_distrib,map_prod]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin n => (volume:Measure ℝ))
    (fun (i : Fin n) (u:ℝ) => Complex.exp (-(I*u*(p i)))*f i (q i+u/2)*conj (g i (q i-u/2)))]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
theorem wignerN_packets {n : ℕ} (z w : Fin n → ℂ) (q p : Fin n → ℝ) :
    wignerN (packetTensor (fun i => hermitePacket (z i))) (packetTensor (fun i => hermitePacket (w i))) q p =
      ∏ i, (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)) *
      Complex.exp (-(q i:ℂ)^2-(p i:ℂ)^2+2*((q i:ℂ)-I*p i)*z i+2*((q i:ℂ)+I*p i)*conj (w i)-2*z i*(conj (w i))) := by
  rw [wignerN_product]
  exact Finset.prod_congr rfl fun i _ => wigner1_packets (z i) (w i) (q i) (p i)
#print axioms wignerN_product
#print axioms wignerN_packets
end
end Flandrin
