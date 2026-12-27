module
public import OpposingLowActualDetuning

@[expose] public section

/-! The physical low shell carved out of the smooth global window,
with the central strip deleted and the relative detuning cutoff retained. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask)
open scoped ContDiff
variable {e M a c L c₀ d q : ℝ} {ψ : ℝ → ℝ} {p : ℝ × ℝ}

def actualFactors (e M L c₀ : ℝ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) :=
  (1-actualBump (tubeCoordinate e p/(L*(1/M)))) *
    actualBump (tubeCoordinate e p/(c₀*p.1)) * ψ p.1

def actualShell (e M a c L c₀ : ℝ) (ψ : ℝ → ℝ) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((smoothWindow e M a c p * actualFactors e M L c₀ ψ p * actualZ (p.1/q) : ℝ):ℂ)
  else 0

theorem actualShell_measurable (hψ : Continuous ψ) :
    Measurable (actualShell e M a c L c₀ ψ q) := by
  have ht := (tubeCoordinate_continuous e).measurable
  have hw := (smoothWindow_contDiff e M a c).continuous.measurable
  have hz := actualBump_plateau.smooth.continuous.measurable
  unfold actualShell actualFactors actualZ
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))
  · fun_prop
  · exact measurable_const

theorem actualShell_bound (hψ : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (p : ℝ × ℝ) :
    ‖actualShell e M a c L c₀ ψ q p‖ ≤ 1 := by
  have mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      x*y ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have sub (x : ℝ) : 1-actualBump x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (actualBump_unit _).2,sub_le_self _ (actualBump_unit _).1⟩
  have hh : actualFactors e M L c₀ ψ p ∈ Icc (0:ℝ) 1 :=
    mul (mul (sub _) (actualBump_unit _)) (hψ _)
  have hu := mul (mul (smoothWindow_range e M a c p) hh) (actualZ_unit (p.1/q))
  unfold actualShell
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2
  · simp

theorem actualShell_support (hq : 0 < q) (hq' : 2*q ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hp : actualShell e M a c L c₀ ψ q p ≠ 0) :
    p.1/q ∈ Icc (1/2:ℝ) 2 ∧ 0 < p.2 ∧ |gamma (shearB e) p.1 p.2| ≤ 3*c₀ := by
  unfold actualShell at hp
  split at hp
  next h =>
    have hz : actualZ (p.1/q) ≠ 0 := fun h => hp (by rw [h,mul_zero,Complex.ofReal_zero])
    have hh : actualBump (tubeCoordinate e p/(c₀*p.1)) ≠ 0 := by
      intro hn
      apply hp
      simp [actualFactors,hn]
    have hs := actualZ_support (div_pos h.1 hq) hz
    refine ⟨hs,h.2,actual_detuning (show 1 ≤ shearB e from le_add_of_nonneg_right
      (by positivity : 0 ≤ e^2/4)) h.2 h.1 (((div_le_iff₀ hq).mp hs.2).trans hq') hc hc' ?_⟩
    rwa [tubeCoordinate,abs_of_pos h.2] at hh
  next => exact (hp rfl).elim

theorem actualShell_low (hq : 0 < q) (hq' : 2*q ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1) (hd : 3*c₀ ≤ d)
    (hψ : Continuous ψ) (hψ' : ∀ x, ψ x ∈ Icc (0:ℝ) 1) :
    LowMask (paperB e) q d (actualShell e M a c L c₀ ψ q) := by
  refine ⟨actualShell_measurable hψ,actualShell_bound hψ',?_⟩
  intro p hp
  obtain ⟨⟨hl,hr⟩,ht,hg⟩ := actualShell_support hq hq' hc hc' hp
  exact ⟨⟨by linarith,by linarith⟩,ht,hg.trans hd⟩

end Flandrin.OpposingTemporal.Stationary.Low
