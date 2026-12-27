module
public import LaplaceSpectrum

@[expose] public section
namespace Flandrin
open MeasureTheory Real Set
noncomputable section
theorem cauchy_window_lower {e D g L:ℝ} (he:0<e) (hD:1≤D) (hg:|g|≤2) (hL:0≤L)
    (W:ℝ→ℝ) (hW:∀v,0≤W v) (hi:Integrable fun v=>cauchyFreq (e/D) v*W v)
    (hres:∀v,|2*Real.pi*v+g|≤1/D→L≤W v) :
 (2*e/(e^2+9)/Real.pi)*L/D^2 ≤ ∫v,cauchyFreq (e/D) v*W v := by
  have hd:0<D := lt_of_lt_of_le zero_lt_one hD
  have hp:0<2*Real.pi:=by positivity
  have hd1:1/D≤1 := (div_le_one hd).mpr hD
  let lo:=(-g-1/D)/(2*Real.pi)
  let up:=(-g+1/D)/(2*Real.pi)
  have hlu:lo≤up := by dsimp [lo,up];gcongr;linarith [one_div_pos.mpr hd]
  have hwin (v:ℝ) (hv:v∈Icc lo up) : |2*Real.pi*v+g|≤1/D := by
    have h1:= (div_le_iff₀ hp).mp hv.1
    have h2:= (le_div_iff₀ hp).mp hv.2
    rw [abs_le];constructor <;> linarith
  have hdens (v:ℝ) (hv:v∈Icc lo up) : 2*e/(e^2+9)/D ≤ cauchyFreq (e/D) v := by
    have h1:|2*Real.pi*v|≤3 := by
      calc
       _ = |(2*Real.pi*v+g)-g| := by ring_nf
       _ ≤ |2*Real.pi*v+g|+|g| := abs_sub _ _
       _ ≤ 3 := by linarith [hwin v hv]
    have h2:e/D≤e := (div_le_iff₀ hd).mpr (by nlinarith)
    have H:(e/D)^2+(2*Real.pi*v)^2 ≤ e^2+9 := by
      have h3:=sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      nlinarith [sq_le_sq₀ (div_nonneg he.le hd.le) he.le |>.mpr h2]
    unfold cauchyFreq
    calc
     _ = 2*(e/D)/(e^2+9) := by ring
     _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) H
  have hband (v:ℝ) (hv:v∈Icc lo up) : (2*e/(e^2+9)/D)*L ≤ cauchyFreq (e/D) v*W v :=
    mul_le_mul (hdens v hv) (hres v (hwin v hv)) hL (cauchyFreq_pos (div_pos he hd) v).le
  have H:=setIntegral_ge_of_const_le_real (μ:=volume) measurableSet_Icc (measure_Icc_lt_top.ne) hband hi.integrableOn
  rw [Real.volume_real_Icc_of_le hlu] at H
  calc
    _ = (2*e/(e^2+9)/D)*L*(up-lo) := by dsimp [up,lo];field_simp;ring
    _ ≤ _ := H
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun v=>mul_nonneg (cauchyFreq_pos (div_pos he hd) v).le (hW v))
#print axioms cauchy_window_lower
end
end Flandrin