module
public import OpposingShellFourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

open FourierTransform SchwartzMap
open scoped ContDiff

theorem inverse_scale (hd : Module.finrank ℝ X = 4) {t : ℝ} (ht : 0 < t)
    (m : X → ℂ) (z : X) :
    𝓕⁻ (fun w => m (t⁻¹ • w)) z = t^4 • 𝓕⁻ m (t • z) := by
  rw [Real.fourierInv_eq,Real.fourierInv_eq,← hd,
    ← Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      mul_inv_cancel₀ ht.ne',one_mul]

/-- A single fixed profile suffices for all the input frequency cutoffs.
A smooth compactly supported profile defines a Schwartz map. -/
def Scaled (F : ℤ → Symbol X) (M : ℝ) (φ : 𝓢(X,ℂ)) :=
  ∀ q, (F q).value = fun w => φ ((frequency M q)⁻¹ • w)

def kernelSize (φ : 𝓢(X,ℂ)) (N : ℕ) : ℝ :=
  2 ^ (N+4) * ((Finset.Iic ((N+4,0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ X ℂ)) (𝓕⁻ φ)

theorem kernelSize_bound (φ : 𝓢(X,ℂ)) (N : ℕ) (z : X) :
    ‖𝓕⁻ (φ : X → ℂ) z‖ * (1+‖z‖)^(N+4) ≤ kernelSize φ N := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ)
    (m:=(N+4,0)) (k:=N+4) (n:=0) le_rfl le_rfl (𝓕⁻ φ) z
  rw [norm_iteratedFDeriv_zero,SchwartzMap.fourierInv_coe] at h
  rw [mul_comm]
  exact h

theorem kernelSize_nonneg (φ : 𝓢(X,ℂ)) (N : ℕ) : 0 ≤ kernelSize φ N :=
  le_trans (by positivity) (kernelSize_bound φ N 0)

variable {F P P' : ℤ → Symbol X} {φ : 𝓢(X,ℂ)} {a b : ℝ}

theorem Scaled.integrable (h : Scaled F M φ) (hM : 0 < M) (q : ℤ) :
    Integrable (F q).value := by
  rw [h q]
  exact φ.integrable.comp_smul (inv_ne_zero (frequency_pos hM q).ne')

theorem Scaled.decay (h : Scaled F M φ) (hM : 0 < M)
    (hd : Module.finrank ℝ X = 4) (N : ℕ) :
    KernelDecay M (kernelSize φ N) N (fun q => 𝓕⁻ (F q).value) := by
  intro q z
  have ht := frequency_pos hM q
  have hb := kernelSize_bound φ N (frequency M q • z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hb
  dsimp only
  rw [h q,inverse_scale hd ht,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ht 4),
    mul_assoc,mul_comm (kernelSize φ N)]
  exact mul_le_mul_of_nonneg_left hb (pow_pos ht 4).le

theorem Scaled.escape_estimate [Nontrivial X] (hF : Scaled F M φ)
    (h : Enlarged P P' M a b) (hM : 0 < M)
    (hd : Module.finrank ℝ X = 4) (N : ℕ) :
    Bessel (fun q => escape (posOp (P q)) (freqOp (F q)) (posOp (P' q)))
      (loss X b * rate (kernelSize φ N) a M N * cost) :=
  fourier_escape (hF.integrable hM) (hF.decay hM hd N) h hM (kernelSize_nonneg φ N) hd

end Flandrin.OpposingShell
