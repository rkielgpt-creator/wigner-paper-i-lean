module
public import CutClock
public import PhaseMeas

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Real Filter Set Finset
open scoped BigOperators
noncomputable section
def shearS {d:ℕ} (b:ℝ) (x:PhaseX d) : ℝ := ∑i,((x i).1^2+b*(x i).2^2)
def shearT {d:ℕ} (x:PhaseX d) : ℝ := ∑i,(x i).1*(x i).2
def shearCut {d:ℕ} (b e R:ℝ) : Set (PhaseX d) :=
  {x|shearS b x+e*shearT x≤R ∧ shearS b x-e*shearT x≤R}
theorem shearCut_eq {d:ℕ} (b e R:ℝ) (he:0≤e) :
  shearCut (d:=d) b e R={x|shearS b x +e*|shearT x|≤R} := by
  ext x;change (_ ∧ _) ↔ shearS b x+e*|shearT x|≤R
  rcases le_total 0 (shearT x) with h|h
  · rw [abs_of_nonneg h];constructor
    · exact And.left
    · intro hh;exact ⟨hh,by linarith [mul_nonneg he h]⟩
  · rw [abs_of_nonpos h];constructor
    · intro hh;linarith [hh.2]
    · intro hh;constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos he h]
theorem shear_clock {d:ℕ} (b e s:ℝ) (hb:0≤b) (he:0≤e) (hs:0<s)
    (W:PhaseX d→ℂ) (hW:Integrable W (phaseVolume d)) :
  (∫R, (∫x in shearCut b e R,W x ∂phaseVolume d) ∂ProbabilityTheory.expMeasure s)=
  ∫x,(Real.exp (-(s*shearS b x)):ℂ)*(Real.exp (-(s*e)*|shearT x|):ℂ)*W x ∂phaseVolume d := by
  letI : SigmaFinite (phaseVolume d) := by unfold phaseVolume;infer_instance
  simp_rw [shearCut_eq b e _ he]
  rw [cutoff_clock (phaseVolume d) _ (by unfold shearS shearT;fun_prop) (by filter_upwards with x;apply add_nonneg <;> first | exact mul_nonneg he (abs_nonneg _) | exact Finset.sum_nonneg fun i _=>add_nonneg (sq_nonneg _) (mul_nonneg hb (sq_nonneg _))) W hW s hs]
  apply integral_congr_ae;filter_upwards with x
  rw [show -(s*(shearS b x+e*|shearT x|))= -(s*shearS b x)+ (-(s*e)*|shearT x|) by ring, Real.exp_add]
  push_cast;rfl
#print axioms shear_clock
end
end Flandrin