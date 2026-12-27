module
public import ShearVacuumRoot
public import FlatPhysical
public import FixedCountBlockSpace
@[expose] public section

/-! Vacuum matrix element in every finite dimension with the physical
Wigner and Lebesgue normalizations. -/
noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex FixedCount
open scoped ComplexConjugate
variable {n d : ℕ}

def symbol (b : ℝ) (s : ℂ) (t : ℝ) (x : PhaseX d) : ℂ :=
  exp (-s * shearS b x - I * t * shearT x)

theorem symbol_prod (b : ℝ) (s : ℂ) (t : ℝ) (x : PhaseX d) :
    symbol b s t x = ∏ i, gaussianPair s (b*s) t (x i) := by
  unfold symbol shearS shearT gaussianPair
  rw [← exp_sum]
  congr 1
  simp only [ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ofReal_add,ofReal_mul,ofReal_pow]
  ring

theorem symbol_L1 {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    Integrable (symbol b s t) (phaseVolume d) := by
  have hc : 0 < (b*s).re := by simp [mul_re]; positivity
  exact (Integrable.fintype_prod (fun _ : Fin d => gaussianPair_L1 hs hc t)).congr
    (ae_of_all _ fun x => (symbol_prod _ _ _ x).symm)

def vacuum (d : ℕ) := physicalHermite (0 : Fin d → ℕ)

theorem symbol_vacuum (b : ℝ) (s : ℂ) (t : ℝ) (x : PhaseX d) :
    symbol b s t x * wignerPhase (vacuum d) (vacuum d) x =
      (Real.pi:ℂ)⁻¹^d * ∏ i, gaussianPair (1+s) (1+b*s) t (x i) := by
  rw [symbol_prod,wignerPhase,vacuum,physicalHermite_vacuum_cross]
  simp only [gammaCoeff,Pi.zero_apply,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    Real.sqrt_one,ofReal_one,mul_one,Finset.prod_const_one,map_one,gaussianFactor]
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold gaussianPair qCoord pCoord
  rw [ofReal_exp,← exp_add]
  congr 1
  simp only [ofReal_sub,ofReal_neg,ofReal_pow]
  ring

theorem vacuum_element (b : ℝ) (s : ℂ) (t : ℝ) (n : ℕ) :
    (∫ x, symbol b s t x * wignerPhase (vacuum n) (vacuum n) x ∂phaseVolume n) =
      moment b s t ^ n := by
  simp_rw [symbol_vacuum]
  let f (_ : Fin n) := gaussianPair (1+s) (1+b*s) t
  rw [integral_const_mul]
  change _ * (∫ x : PhaseX n, ∏ i, f i (x i)) = _
  rw [integral_fintype_prod_volume_eq_prod f]
  simp only [f,Finset.prod_const,Finset.card_univ,Fintype.card_fin,moment,mul_pow]
  rfl

#print axioms symbol_L1
#print axioms vacuum_element
end Flandrin.ShearVacuum
