module
public import FixedSchwartzActions
public import FixedSchwartzTurn
public import ShearVacuumNorm
@[expose] public section
/-! Multiplication by characters in the physical Wigner convention. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Filter FixedCount
open scoped ComplexConjugate
variable {d : ℕ}

def phaseCharacter (b p : Vec d) : ℂ :=
  exp (∑ i, 2*I*(b i)*(p i))

theorem phaseCharacter_norm (b p : Vec d) : ‖phaseCharacter b p‖ = 1 := by
  simp [phaseCharacter, norm_exp, re_sum, mul_re, mul_im]

theorem wigner_opposite (b : Vec d) (F G : PhysicalH d) (q p : Vec d) :
    wignerN (posUnit b F) (posUnit (-b) G) q p = phaseCharacter b p * wignerN F G q p := by
  change wignerN (posShift b F) (posShift (-b) G) q p = _
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
    ← wigner_hilbert _ _ _ _ (posShift_ae b F) (posShift_ae (-b) G)]
  unfold wignerN phaseCharacter
  rw [mul_left_comm (exp _)]
  congr 1
  rw [← integral_const_mul]
  let g := fun u : Vec d => exp (∑ i, -(I*(u i)*(p i))) *
    F (fun i => q i+u i/2) * conj (G (fun i => q i-u i/2))
  let f := fun u : Vec d => exp (∑ i,2*I*(b i)*(p i)) * g u
  change _ = ∫ u, f u
  rw [← integral_add_left_eq_self (μ:=volume) f (b+b)]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [f,g]
  have h₁ : b+(fun i => q i+u i/2) = (fun i => q i+(b+b+u) i/2) := by
    ext i; simp; ring
  have h₂ : -b+(fun i => q i-u i/2) = (fun i => q i-(b+b+u) i/2) := by
    ext i; simp; ring
  rw [h₁,h₂,← mul_assoc,← mul_assoc,← exp_add,← Finset.sum_add_distrib]
  congr 4
  funext i
  simp only [Pi.add_apply, ofReal_add]
  ring

def qModulation (b : Vec d) : PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d :=
  ((quarterTurn d).trans (posUnit b)).trans (quarterTurn d).symm

theorem wigner_opposite_q (b : Vec d) (F G : PhysicalH d) (q p : Vec d) :
    wignerN (qModulation b F) (qModulation (-b) G) q p = phaseCharacter b q * wignerN F G q p := by
  simp only [qModulation,LinearIsometryEquiv.trans_apply,wigner_invTurn,wigner_opposite,
    wigner_quarterTurn,neg_neg]

theorem qModulation_test (b : Vec d) {F : PhysicalH d} (h : IsSchwartzWave F) :
    IsSchwartzWave (qModulation b F) :=
  (h.quarterTurn.position b).quarterTurn_symm

#print axioms wigner_opposite
#print axioms wigner_opposite_q
#print axioms qModulation_test
end Flandrin.ShearVacuum
