module
public import ShearGeometry

@[expose] public section

/-!
# The two noncommutation claims in Proposition 6.2

OUR-ADAPTATION of the final calculation in `opposing-shears.tex` at
37937ab3fd8f2eaefcfdee99b09dd80ef641270f. This extends the two-by-two
calculation in `ShearComparison` to the actual Gram matrices in all
dimensions, and computes the Poisson bracket by coordinate derivatives.
The shear maps themselves commute.
-/

namespace Flandrin

open Finset Matrix
open scoped Matrix
noncomputable section

/-- Pull back the round energy by the physical shear with coefficient `e / 2`. -/
def shearHamiltonian {d : ℕ} (e : ℝ) (x : PhaseX d) : ℝ :=
  quadraticWindow (fun _ => 1) (tiltPhase (e / 2) x)

theorem shearHamiltonian_eq {d : ℕ} (e : ℝ) (x : PhaseX d) :
    shearHamiltonian e x = shearS (1 + e ^ 2 / 4) x + e * shearT x := by
  rw [shearHamiltonian, tilted_energy, show (e / 2) ^ 2 = e ^ 2 / 4 by ring,
    show 2 * (e / 2) = e by ring]

/-- The Gram matrix in the manuscript's split position and momentum coordinates. -/
def shearGram (d : ℕ) (e : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  (tiltMatrix d (e / 2))ᵀ * tiltMatrix d (e / 2)

theorem shearGram_represents {d : ℕ} (e : ℝ) (x : PhaseX d) :
    splitP d x ⬝ᵥ (shearGram d e *ᵥ splitP d x) = shearHamiltonian e x := by
  rw [shearGram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h : tiltMatrix d (e / 2) *ᵥ splitP d x = splitP d (tiltPhase (e / 2) x) := by
    rw [← tilt_phase_eq, sympP_apply, LinearEquiv.apply_symm_apply]
  rw [h, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  unfold shearHamiltonian quadraticWindow
  apply Finset.sum_congr rfl
  intro i _
  simp [splitP, sq]

/-- In every plane the off-diagonal commutator entry is `e * (b - 1)`. -/
theorem shearGram_commutator_entry {d : ℕ} (e : ℝ) (i : Fin d) :
    (shearGram d e * shearGram d (-e) - shearGram d (-e) * shearGram d e)
      (Sum.inl i) (Sum.inr i) = e * ((1 + e ^ 2 / 4) - 1) := by
  simp [shearGram, tiltMatrix, bUpper, Matrix.fromBlocks_transpose,
    Matrix.transpose_smul, Matrix.fromBlocks_multiply]
  ring

/-- Directional derivative in the i-th position-momentum coordinate plane. -/
def phasePartial {d : ℕ} (F : PhaseX d → ℝ) (x : PhaseX d) (i : Fin d) (a b : ℝ) : ℝ :=
  deriv (fun t : ℝ => F (Function.update x i ((x i).1 + t * a, (x i).2 + t * b))) 0

/-- Poisson bracket with the position derivative first. -/
def phasePoisson {d : ℕ} (F G : PhaseX d → ℝ) (x : PhaseX d) : ℝ :=
  ∑ i, (phasePartial F x i 1 0 * phasePartial G x i 0 1 -
    phasePartial F x i 0 1 * phasePartial G x i 1 0)

private theorem shear_partial {d : ℕ} (e : ℝ) (x : PhaseX d) (i : Fin d) (a b : ℝ) :
    phasePartial (shearHamiltonian e) x i a b =
      2 * ((x i).1 + e / 2 * (x i).2) * (a + e / 2 * b) + 2 * (x i).2 * b := by
  let r := ∑ j ∈ univ.erase i, (((x j).1 + e / 2 * (x j).2) ^ 2 + (x j).2 ^ 2)
  have hline : (fun t : ℝ => shearHamiltonian e
      (Function.update x i ((x i).1 + t * a, (x i).2 + t * b))) =
      (fun t => (((x i).1 + t * a + e / 2 * ((x i).2 + t * b)) ^ 2 +
        ((x i).2 + t * b) ^ 2) + r) := by
    funext t
    unfold shearHamiltonian quadraticWindow
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    apply congrArg₂ (· + ·)
    · simp [tiltPhase]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [tiltPhase, Function.update_of_ne (mem_erase.mp hj).1]
  have hq := ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add (x i).1
  have hp := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add (x i).2
  have hd := (((hq.add (hp.const_mul (e / 2))).pow 2).add (hp.pow 2)).add_const r
  rw [phasePartial, hline]
  refine hd.deriv.trans ?_
  norm_num

theorem opposing_shear_poisson {d : ℕ} (e : ℝ) (x : PhaseX d) :
    phasePoisson (shearHamiltonian e) (shearHamiltonian (-e)) x =
      -4 * e * ∑ i, ((x i).1 ^ 2 - (1 + e ^ 2 / 4) * (x i).2 ^ 2) := by
  rw [phasePoisson, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shear_partial]
  ring

/-- In every positive dimension both obstructions hold for each fixed positive shear. -/
theorem opposing_shear_noncommutation (d : ℕ) (hd : 0 < d) {e : ℝ} (he : 0 < e) :
    shearGram d e * shearGram d (-e) ≠ shearGram d (-e) * shearGram d e ∧
    ∃ x : PhaseX d, phasePoisson (shearHamiltonian e) (shearHamiltonian (-e)) x ≠ 0 := by
  constructor
  · intro h
    have hh := shearGram_commutator_entry e (⟨0, hd⟩ : Fin d)
    rw [h, sub_self, Matrix.zero_apply, add_sub_cancel_left] at hh
    exact (by positivity : 0 < e * (e ^ 2 / 4)).ne hh
  · refine ⟨fun _ => (1, 0), ?_⟩
    rw [opposing_shear_poisson]
    simp [he.ne', hd.ne']

#print axioms shearHamiltonian_eq
#print axioms shearGram_represents
#print axioms shearGram_commutator_entry
#print axioms opposing_shear_poisson
#print axioms opposing_shear_noncommutation

end
end Flandrin
