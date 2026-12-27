module
public import CompareLogarithm

@[expose] public section

/-! The two matrix surfaces and their relative logarithm.
The comparison surface is symmetric in the two half factors. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

def comparisonC (P Q : Mat d) (x y : ℝ) :=
  halfCayley Q y * coeffC P Q x 0 * halfCayley Q y

def relativeC (P Q : Mat d) (x y : ℝ) :=
  (comparisonC P Q x y)⁻¹ * coeffC P Q x y

def relativeLog (P Q : Mat d) (x y : ℝ) :=
  localLog (relativeC P Q x y)

theorem comparisonC_zero (P Q : Mat d) : comparisonC P Q 0 0 = 1 := by
  simp [comparisonC,halfCayley_zero,coeffC_zero]

theorem relativeC_zero (P Q : Mat d) : relativeC P Q 0 0 = 1 := by
  simp [relativeC,comparisonC_zero,coeffC_zero]

theorem relativeLog_zero (P Q : Mat d) : relativeLog P Q 0 0 = 0 := by
  rw [relativeLog,relativeC_zero,localLog_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inverse_smooth {f : E → Mat d} (hf : ContDiffAt ℝ 3 f 0)
    (h : IsUnit (f 0)) : ContDiffAt ℝ 3 (fun p => (f p)⁻¹) 0 := by
  have hi : ContDiffAt ℝ 3 Ring.inverse (f 0) := by
    obtain ⟨u,hu⟩ := h
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hi.comp 0 hf

theorem coeffC_smooth (P Q : Mat d) {f g : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0)
    (hz : f 0 = 0) (hw : g 0 = 0) :
    ContDiffAt ℝ 3 (fun p => coeffC P Q (f p) (g p)) 0 := by
  have hj : ContDiffAt ℝ 3 (fun p => paperJ d * mix P Q (f p) (g p)) 0 :=
    contDiffAt_const.mul ((hf.smul contDiffAt_const).add (hg.smul contDiffAt_const))
  have hi := inverse_smooth ((contDiffAt_const (c := (1 : Mat d))).sub hj)
    (by simp [mix,hz,hw])
  exact hi.mul (contDiffAt_const.add hj)

theorem log_smooth {f : E → Mat d} (hf : ContDiffAt ℝ 3 f 0)
    (hz : f 0 = 1) : ContDiffAt ℝ 3 (fun p => localLog (f p)) 0 := by
  have hl : ContDiffAt ℝ 3 localLog (f 0) := by rw [hz];exact localLog_diff d
  exact hl.comp 0 hf

theorem halfCayley_smooth (Q : Mat d) : ContDiffAt ℝ 3 (halfCayley Q) 0 := by
  have hl := log_smooth (coeffC_smooth Q Q contDiffAt_id (contDiffAt_const (c := 0))
    rfl rfl) (coeffC_zero Q Q)
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
    ((contDiffAt_const (c := (1/2:ℝ))).smul hl)

theorem comparisonC_smooth (P Q : Mat d) :
    ContDiffAt ℝ 3 (Function.uncurry (comparisonC P Q)) 0 := by
  have hh : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => halfCayley Q p.2) 0 :=
    ContDiffAt.comp (g := halfCayley Q) (f := @Prod.snd ℝ ℝ) (0:ℝ × ℝ)
      (halfCayley_smooth Q) contDiffAt_snd
  have hc : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => coeffC P Q p.1 0) 0 :=
    coeffC_smooth P Q contDiffAt_fst contDiffAt_const rfl rfl
  exact (hh.mul hc).mul hh

theorem relativeC_smooth (P Q : Mat d) :
    ContDiffAt ℝ 3 (Function.uncurry (relativeC P Q)) 0 := by
  have hi := inverse_smooth (comparisonC_smooth P Q)
    (show IsUnit (comparisonC P Q 0 0) by rw [comparisonC_zero];exact isUnit_one)
  have hc : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => coeffC P Q p.1 p.2) 0 :=
    coeffC_smooth P Q contDiffAt_fst contDiffAt_snd rfl rfl
  exact hi.mul hc

theorem relativeLog_smooth (P Q : Mat d) :
    ContDiffAt ℝ 3 (Function.uncurry (relativeLog P Q)) 0 :=
  log_smooth (relativeC_smooth P Q) (relativeC_zero P Q)

theorem relativeLog_exp (P Q : Mat d) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
      comparisonC P Q p.1 p.2 * exp (relativeLog P Q p.1 p.2) = coeffC P Q p.1 p.2 := by
  have ht : Tendsto (Function.uncurry (relativeC P Q)) (𝓝 0) (𝓝 1) := by
    have h := (relativeC_smooth P Q).continuousAt.tendsto
    rw [show Function.uncurry (relativeC P Q) 0 = 1 from relativeC_zero P Q] at h
    exact h
  have hu : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), IsUnit (comparisonC P Q p.1 p.2) :=
    (comparisonC_smooth P Q).continuousAt.eventually
      (Units.isOpen.eventually_mem (show IsUnit (comparisonC P Q 0 0) by
        rw [comparisonC_zero];exact isUnit_one))
  filter_upwards [ht.eventually (exp_localLog d),hu] with p he hp
  change exp (relativeLog P Q p.1 p.2) = relativeC P Q p.1 p.2 at he
  rw [he,relativeC,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hp),Matrix.one_mul]

#print axioms relativeLog_smooth
#print axioms relativeLog_exp
end Flandrin.Graph
