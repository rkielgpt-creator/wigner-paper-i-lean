module
public import OpposingProfileMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M q a₁ c₁ L c₀ d₀ : ℝ} {ψ : ℝ → ℝ} {x : ℝ × ℝ}

/-- Transfer the dyadic temporal factor from the actual mask to the
chart amplitude without changing the original integration measure. -/
def bareMask (q : ℝ) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :=
  m x / (actualZ (x.1/q):ℂ)

theorem actual_factor_nonzero (h : actualShell e M a₁ c₁ L c₀ ψ q x ≠ 0) :
    (actualZ (x.1/q):ℂ) ≠ 0 := by
  intro hz
  apply h
  unfold actualShell
  split
  · rw [Complex.ofReal_mul,hz,mul_zero]
  · rfl

theorem bare_support :
    Function.support (bareMask q (actualShell e M a₁ c₁ L c₀ ψ q)) =
      Function.support (actualShell e M a₁ c₁ L c₀ ψ q) := by
  ext p
  simp only [Function.mem_support,bareMask]
  exact ⟨fun h hn => h (by rw [hn,zero_div]),fun h => div_ne_zero h (actual_factor_nonzero h)⟩

theorem bare_low (hm : LowMask (paperB e) q d₀ (actualShell e M a₁ c₁ L c₀ ψ q))
    (hψ : ∀ τ, ψ τ ∈ Icc (0:ℝ) 1) :
    LowMask (paperB e) q d₀ (bareMask q (actualShell e M a₁ c₁ L c₀ ψ q)) := by
  refine ⟨?_,?_,?_⟩
  · have hb := actualBump_plateau.smooth.continuous.measurable
    exact hm.measurable.div (Complex.measurable_ofReal.comp (by unfold actualZ;fun_prop))
  · intro p
    by_cases hp : actualShell e M a₁ c₁ L c₀ ψ q p = 0
    · simp [bareMask,hp]
    have hz := actual_factor_nonzero hp
    have hu := actualShell_bound (e:=e) (M:=M) (a:=a₁) (c:=c₁) (L:=L) (c₀:=c₀)
      (q:=p.1) hψ p
    unfold bareMask actualShell
    unfold actualShell at hu
    split
    next h =>
      have hone : actualZ 1 = 1 := by
        change retainedShell 1 = 1
        rw [retainedShell,retained_cut_one _ (by norm_num),
          retained_cut_zero _ (by norm_num),sub_zero]
      rw [ite_eq_left h,div_self h.1.ne',hone,mul_one] at hu
      rw [Complex.ofReal_mul,mul_div_cancel_right₀ _ hz]
      exact hu
    next => simp
  · intro p hp
    exact hm.band p (fun hn => hp (by rw [bareMask,hn,zero_div]))

#print axioms actual_factor_nonzero
#print axioms bare_support
#print axioms bare_low
end Flandrin.OpposingTemporal.Stationary.Low
