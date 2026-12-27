module
public import Phases
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Flandrin
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
def phaseCut {d:ℕ} (rates:Fin d→ℝ) (R:ℝ) : Set (Fin d→ℝ×ℝ) := {x|quadraticWindow rates x≤R}
theorem phaseCut_closed {d:ℕ} (rates:Fin d→ℝ) (R:ℝ) : IsClosed (phaseCut rates R) := by
  apply isClosed_le _ continuous_const; unfold quadraticWindow; fun_prop
theorem phaseCut_compact {d:ℕ} (rates:Fin d→ℝ) (hp:∀i,0<rates i) (R:ℝ) (hR:0≤R) : IsCompact (phaseCut rates R) := by
  let B (i:Fin d) := Real.sqrt (R/rates i)
  let I (i:Fin d) := Icc (-(B i)) (B i)
  have hc : IsCompact (Set.pi univ (fun i=>(I i)×ˢ(I i))) := isCompact_univ_pi fun i=>isCompact_Icc.prod isCompact_Icc
  apply hc.of_isClosed_subset (phaseCut_closed rates R)
  intro x hx
  change (∑i,rates i*((x i).1^2+(x i).2^2))≤R at hx
  intro i _
  have hx' : rates i*((x i).1^2+(x i).2^2)≤R := (Finset.single_le_sum (f:=fun j=>rates j*((x j).1^2+(x j).2^2))
    (fun j _=>mul_nonneg (hp j).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (Finset.mem_univ i)).trans hx
  have hh : (x i).1^2+(x i).2^2≤R/rates i := (le_div_iff₀ (hp i)).mpr (by simpa only [mul_comm] using hx')
  have hs : B i^2=R/rates i := Real.sq_sqrt (div_nonneg hR (hp i).le)
  have hb : 0≤B i := Real.sqrt_nonneg _
  change (-B i≤(x i).1 ∧ (x i).1≤B i) ∧ (-B i≤(x i).2 ∧ (x i).2≤B i)
  constructor <;> constructor <;> nlinarith [sq_nonneg (x i).1,sq_nonneg (x i).2]
theorem phaseCut_finite {d:ℕ} (rates:Fin d→ℝ) (hp:∀i,0<rates i) (R:ℝ) (hR:0≤R) :
    IsFiniteMeasure ((phaseVolume d).restrict (phaseCut rates R)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  change (volume:Measure (Fin d→ℝ×ℝ)) (phaseCut rates R)<∞
  exact (phaseCut_compact rates hp R hR).measure_lt_top
#print axioms phaseCut_finite
end
end Flandrin
