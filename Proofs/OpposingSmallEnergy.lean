module
public import OpposingSmallNormalize
public import ShearVacuumProfile

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}
open scoped ContDiff

/-- Smooth cutoffs acting on squared radii. -/
structure EnergyMask where
  fn : ℝ → ℝ
  smooth : ContDiff ℝ ∞ fn
  unit : ∀ t, fn t ∈ Icc (0:ℝ) 1

def diskMask (s : ℝ) : EnergyMask where
  fn := fun t => inverseBump (t/s^2)
  smooth := inverseBump.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => t/s^2) by fun_prop)
  unit := fun _ => ⟨inverseBump.nonneg,inverseBump.le_one⟩

theorem diskMask_one (hr : 0 < r) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ r) :
    (diskMask r).fn (y^2) = 1 := by
  apply bump_one
  rw [abs_of_nonneg (by positivity : 0 ≤ y^2/r^2),div_le_one (by positivity)]
  exact pow_le_pow_left₀ hy hu 2

theorem diskMask_zero (hr : 0 < r) {y : ℝ} (hy : 2*r ≤ y) :
    (diskMask r).fn (y^2) = 0 := by
  apply bump_zero
  rw [abs_of_nonneg (by positivity : 0 ≤ y^2/r^2),le_div_iff₀ (by positivity)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) hy 2
  linarith [sq_nonneg r]

def annularMask (a b : ℝ) : EnergyMask where
  fn := fun t => (diskMask b).fn t * (1 - (diskMask (a/2)).fn t)
  smooth := (diskMask b).smooth.mul (contDiff_const.sub (diskMask (a/2)).smooth)
  unit := by
    intro t
    obtain ⟨h₁,h₂⟩ := (diskMask b).unit t
    obtain ⟨h₃,h₄⟩ := (diskMask (a/2)).unit t
    exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),
      (mul_le_of_le_one_right h₁ (by linarith : 1 - (diskMask (a/2)).fn t ≤ 1)).trans h₂⟩

theorem annularMask_one {a b y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    (annularMask a b).fn (y^2) = 1 := by
  have hy := ha.trans_le hay
  change (diskMask b).fn (y^2) * (1 - (diskMask (a/2)).fn (y^2)) = 1
  rw [diskMask_one (hy.trans_le hyb) hy.le hyb,
    diskMask_zero (half_pos ha) (by linarith : 2*(a/2) ≤ y),sub_zero,one_mul]

theorem annularMask_inner {a y : ℝ} (b : ℝ) (ha : 0 < a)
    (hy : 0 ≤ y) (hy' : y ≤ a/2) : (annularMask a b).fn (y^2) = 0 := by
  change (diskMask b).fn (y^2) * (1 - (diskMask (a/2)).fn (y^2)) = 0
  rw [diskMask_one (half_pos ha) hy hy',sub_self,mul_zero]

theorem annularMask_outer {b y : ℝ} (a : ℝ) (hb : 0 < b)
    (hy : 2*b ≤ y) : (annularMask a b).fn (y^2) = 0 := by
  change (diskMask b).fn (y^2) * (1 - (diskMask (a/2)).fn (y^2)) = 0
  rw [diskMask_zero hb hy,zero_mul]

def EnergyMask.physical (p : EnergyMask) (d : ℕ) (s : ℝ) : Cutoff d where
  fn := fun x => p.fn (∑ i, (s⁻¹*x i)^2)
  meas := (p.smooth.continuous.comp
    (show Continuous (fun x : Xspace d => ∑ i, (s⁻¹*x i)^2) by fun_prop)).measurable
  bound := by
    intro x
    rw [abs_of_nonneg (p.unit _).1]
    exact (p.unit _).2

theorem EnergyMask.physical_normalized (p : EnergyMask) (hs : 0 < r) (x : Cart d) :
    (p.physical d r).fn (r • x.ofLp) = p.fn (‖x‖^2) := by
  change p.fn (∑ i, (r⁻¹*(r*x i))^2) = _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [inv_mul_cancel_left₀ hs.ne']

#print axioms annularMask_one
#print axioms annularMask_inner
#print axioms annularMask_outer
#print axioms EnergyMask.physical_normalized
end Flandrin.OpposingCutoff.Small
