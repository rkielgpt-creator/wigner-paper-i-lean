module
public import OpposingCompSquare
public import OpposingCompUniform
public import OpposingOffUniform
public import OpposingCompRowEndpoint
public import OpposingDefectOperator

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {M C a b c d r e ε δ μ L U V W : ℝ} {p : Triple}
variable {χ : ℝ → ℂ} {H : VAmplitude} {n j : ℕ}

def lowerDefect (e a : ℝ) := Defect.lower (shearB e) a
def upperDefect (e b : ℝ) := Defect.upper (shearB e) b
def leftFreq (e : ℝ) := nearLeft (shearB e)
def rightFreq (e : ℝ) := nearRight (shearB e)

theorem lower_pos (e : ℝ) (ha : 0 < a) : 0 < lowerDefect e a := by
  have := zero_lt_one.trans_le (shear_pos e)
  unfold lowerDefect Defect.lower
  positivity

theorem defect_le (e : ℝ) (hp : Panel a b c d r) :
    lowerDefect e a ≤ upperDefect e b := by
  have hβ := zero_lt_one.trans_le (shear_pos e)
  unfold lowerDefect Defect.lower upperDefect Defect.upper
  field_simp
  linarith [hp.input,hp.left,hp.margin]

theorem radial_support {s : Params} (hh : ChartMask a b c d H)
    (hs : Shell ε L s) (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ) (u v : ℝ)
    (hv : v ∉ Icc (inputScale s*a) (inputScale s*b)) : radialBand e j χ H n s u v = 0 := by
  have ht : 0 < inputScale s :=
    mul_pos (mul_pos (zero_lt_one.trans_le hs.R) (pow_pos hs.q _)) (pow_pos hs.rho _)
  have hw : v/inputScale s ∉ Icc a b := fun h =>
    hv ⟨by rw [mul_comm]; exact (le_div_iff₀ ht).mp h.1,
        by rw [mul_comm]; exact (div_le_iff₀ ht).mp h.2⟩
  have hz (z g : ℝ) := hh.outside (p:=(v/inputScale s,z,u/s.R)) (fun hx => hw hx.1) g
  simp only [radialBand,hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

def estimated (e a b C M : ℝ) (p : Triple) (n : ℕ) (G : ℝ → ℝ → ℂ) : Prop :=
  ∃ A : Operator ℝ, Represents G A ∧
    A.comp (posOp (energyWindow a b (inputScale (dyadicParams M p)))) = A ∧
    ‖A‖ ≤ C * gain n (dyadicParams M p).kappa ∧
    ‖A - (posOp (defect M (lowerDefect e a) (upperDefect e b) p.2.2)).comp A‖ ≤
      C / (dyadicParams M p).M^3 ∧
    ∀ k, ‖(posOp (defect M (lowerDefect e a) (upperDefect e b) p.2.2)).comp
      (A.comp (freqOp (offBand (leftFreq e) (rightFreq e) p.1 k)))‖ ≤
      C * offRate k / (dyadicParams M p).M

def common (e a b U V W : ℝ) := U+V+2*√(upperDefect e b-lowerDefect e a)*W

theorem radial_estimate (hp : Panel a b c d r) (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hε : ε ≤ 1/(8*shearB e)) (hs : Shell ε L (dyadicParams M p))
    (hm : 1 ≤ (dyadicParams M p).M) (hh : ChartMask a b c d H)
    (hχ : ContDiff ℝ ∞ χ) (hn : 1 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (h₁ : WholeBound (radialBand e j χ H n (dyadicParams M p))
      (U*gain n (dyadicParams M p).kappa*min 1 (√((dyadicParams M p).M))))
    (h₂ : WholeBound (Defect.lost (shearB e) a b (dyadicParams M p)
      (radialBand e j χ H n (dyadicParams M p))) (V/(dyadicParams M p).M^3))
    (h₃ : ∀ k, OffBandFourier e j χ H n (dyadicParams M p) (leftFreq e) (rightFreq e) p.1 k W) :
    estimated e a b (common e a b U V W) M p n (radialBand e j χ H n (dyadicParams M p)) := by

  have hc := radial_continuous_low hp hb hd hε j n hχ hh hs
  have hz := radial_support hh hs e j n χ
  obtain ⟨A,hA⟩ := h₁.operator_exists hc hz
  have hj := gain_nonneg (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n from hn)) hs.kappa_pos
  have h₀ : 0 < (dyadicParams M p).M := zero_lt_one.trans_le hm
  have h' : 0 ≤ 2*√(upperDefect e b-lowerDefect e a)*W := by positivity
  refine ⟨A,hA,hA.window_input hz,?_,?_,?_⟩
  · refine (hA.norm_le h₁ (by positivity)).trans ?_
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (by unfold common; linarith) hj)
  · exact (Defect.output_error_norm hA (by positivity) h₂).trans
      (div_le_div_of_nonneg_right (by unfold common; linarith) (by positivity))
  · intro k
    refine ((h₃ k).opNorm hW (zero_lt_one.trans_le hs.R) rfl (r:=p.2.2) rfl hm
      (defect_le e hp) hA hc hz).trans ?_
    apply div_le_div_of_nonneg_right _ h₀.le
    exact mul_le_mul_of_nonneg_right (by unfold common; linarith) (by positivity)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

