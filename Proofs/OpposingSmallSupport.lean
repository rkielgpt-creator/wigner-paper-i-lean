module
public import OpposingSmallWindow

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β δ μ A r R l h s U V : ℝ}

/-- Physical low-frequency bounds. The two input position radii
depend only on the original band, hence can be fixed before r. -/
structure LowWindow (β δ μ A R₀ R : ℝ) : Prop where
  initial : InitialBounds β δ μ A
  inner : 0 < R₀
  outer : 0 < R
  ordered : R₀ ≤ R
  annulus : ∀ p ∈ disk δ, ∀ z ∈ times, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    x ≤ R₀ →
    nearTime μ (deriv (timeA β p) z) (deriv (timeC β p) z) (x^2) (y^2) →
    R₀ ≤ y ∧ y ≤ R

theorem InitialBounds.window (hb : InitialBounds β δ μ A) :
    ∃ R₀ R, LowWindow β δ μ A R₀ R := by
  have hA := hb.one
  have hl : 0 < 1/(2*A+1) := one_div_pos.mpr (by linarith)
  let R₀ := Real.sqrt ((1/(2*A+1))/2)
  have hR : 0 < R₀ := Real.sqrt_pos.mpr (half_pos hl)
  refine ⟨R₀,max R₀ (Real.sqrt (3/μ)),hb,hR,hR.trans_le (le_max_left _ _),
    le_max_left _ _,?_⟩
  intro p hp z hz x y hx hy hsmall hn
  obtain ⟨h₁,h₂⟩ := hb.energy hp hz (sq_nonneg x) (sq_nonneg y) hn
  obtain ⟨h₃,h₄⟩ := annulus_from_total hx hy hl h₁ h₂ hsmall
  exact ⟨h₃,h₄.trans (le_max_right _ _)⟩

theorem low_window (e : ℝ) : ∃ δ μ A R₀ R, LowWindow (shearB e) δ μ A R₀ R := by
  obtain ⟨δ,μ,hb⟩ := band_exists (show 1 ≤ shearB e from
    le_add_of_nonneg_right (by positivity : 0 ≤ e^2/4))
  obtain ⟨A,hA⟩ := hb.initial_bounds
  exact ⟨δ,μ,A,hA.window⟩

variable {R₀ γ₀ : ℝ}

/-- The shell cutoff can now be chosen. A further decrease of s or γ₀
preserves the strict separation. -/
theorem LowWindow.select (w : LowWindow β δ μ A R₀ R) (hr : 0 < r) :
    ∃ s γ₀ : ℝ, s ≤ R₀ ∧ γ₀ ≤ δ ∧ SupportChoice A R r s γ₀ := by
  obtain ⟨s,g,hs,hg⟩ := support_choice w.initial.one w.outer hr w.inner
  refine ⟨s,min g δ,hs,min_le_right _ _,hg.out_pos,
    lt_min hg.gamma_pos w.initial.band.radius,?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos (by norm_num) w.outer).le)) hg.margin

theorem LowWindow.coefficients (w : LowWindow β δ μ A R₀ R)
    (hc : SupportChoice A R r s γ₀) (hg : γ₀ ≤ δ)
    {q g z : ℝ} (hq : 0 < q) (hq' : q ≤ δ) (hγ : |g| ≤ γ₀) (hz : z ∈ times) :
    |lowA β ((q,g),z)| ≤ A ∧
      2* |lowA β ((q,g),z)| *s + |g| *(2*R) < π*r := by
  have hp := disk_mem hq.le hq' (hγ.trans hg)
  have ha := (w.initial.bounds _ hp _ hz).1
  exact ⟨ha,hc.separation w.outer ha hγ⟩

theorem LowWindow.physical (w : LowWindow β δ μ A R₀ R)
    (hc : SupportChoice A R r s γ₀) (hg : γ₀ ≤ δ)
    {q t z : ℝ} (hq : 0 < q) (hq' : q ≤ δ) (ht : 0 < t)
    (hγ : |gamma β (q*z) t| ≤ γ₀) (hz : z ∈ times) :
    |alpha β (q*z) t / q| ≤ A ∧
      2* |alpha β (q*z) t / q| *s + |gamma β (q*z) t| *(2*R) < π*r := by
  have hp := disk_mem hq.le hq' (hγ.trans hg)
  have he := low_coefficients_exact (zero_lt_one.trans_le w.initial.band.base)
    hq (times_pos hz) ht (w.initial.band.domain ⟨hp,hz⟩)
  rw [← he.1]
  exact w.coefficients hc hg hq hq' hγ hz

#print axioms low_window
#print axioms LowWindow.select
#print axioms LowWindow.physical
end Flandrin.OpposingTemporal.Stationary.Low
