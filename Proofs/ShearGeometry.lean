module
public import ShearClock
public import Window
public import SympMeasure
public import PivotFactors

@[expose] public section
namespace Flandrin
open MeasureTheory Set Matrix Finset
open scoped Matrix
noncomputable section
def tiltPhase {d:ℕ} (h:ℝ) (x:PhaseX d) : PhaseX d := fun i=>((x i).1+h*(x i).2,(x i).2)
def tiltMatrix (d:ℕ) (h:ℝ) := bUpper (h•(1:Matrix (Fin d) (Fin d) ℝ))
theorem tilt_symplectic (d:ℕ) (h:ℝ) : tiltMatrix d h∈symplecticGroup (Fin d) ℝ := by
  unfold tiltMatrix bUpper
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.transpose_smul]
theorem tilt_phase_eq {d:ℕ} (h:ℝ) (x:PhaseX d) :
 sympP (tiltMatrix d h) (tilt_symplectic d h) x=tiltPhase h x := by
  rw [sympP_apply]
  funext i
  change (((tiltMatrix d h *ᵥ splitP d x) (Sum.inl i),(tiltMatrix d h *ᵥ splitP d x) (Sum.inr i)))=_
  simp [tiltMatrix,bUpper,Matrix.fromBlocks_mulVec,Matrix.smul_mulVec,splitP,tiltPhase]
theorem tilted_energy {d:ℕ} (h:ℝ) (x:PhaseX d) :
 quadraticWindow (fun _=>1) (tiltPhase h x)=shearS (1+h^2) x+(2*h)*shearT x := by
  unfold quadraticWindow shearS shearT tiltPhase
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp
  ring
theorem common_shear_balls {d:ℕ} (e R:ℝ) :
 shearCut (d:=d) (1+e^2/4) e R=
 ((tiltPhase (e/2)) ⁻¹' phaseCut (fun _=>1) R) ∩
 ((tiltPhase (-(e/2))) ⁻¹' phaseCut (fun _=>1) R) := by
  ext x
  change (_ ∧ _)↔ (quadraticWindow _ _ ≤ _ ∧ quadraticWindow _ _ ≤ _)
  rw [tilted_energy,tilted_energy]
  have h1:(e/2)^2=e^2/4:=by ring
  rw [neg_sq,h1]
  rw [show 2*(e/2)=e by ring,show 2*(-(e/2))= -e by ring,neg_mul,←sub_eq_add_neg]
/-- For fixed radius, the two constraints also imply the ordinary round-ball bound. -/
theorem common_shear_finite {d:ℕ} (e R:ℝ) (hR:0≤R) :
 IsFiniteMeasure ((phaseVolume d).restrict (shearCut (1+e^2/4) e R)) := by
  have sub : shearCut (d:=d) (1+e^2/4) e R ⊆ phaseCut (fun _=>1) R := by
    intro x hx
    rcases hx with ⟨h1,h2⟩
    change quadraticWindow _ x≤R
    have h : shearS (1+e^2/4) x≤R := by linarith
    refine le_trans ?_ h
    unfold quadraticWindow shearS
    apply Finset.sum_le_sum;intro i _
    nlinarith [sq_nonneg (e*(x i).2)]
  constructor
  rw [Measure.restrict_apply_univ]
  have hf:=phaseCut_finite (d:=d) (fun _=>1) (fun _=>zero_lt_one) R hR
  have hb:=hf.measure_univ_lt_top
  rw [Measure.restrict_apply_univ] at hb
  exact (measure_mono sub).trans_lt hb
#print axioms common_shear_balls
#print axioms tilt_phase_eq
#print axioms common_shear_finite
end
end Flandrin