module
public import SqueezeChirp

@[expose] public section
namespace Flandrin
open Real
noncomputable section
theorem resonance_lower {D b c:ℝ} (hd:0<D) (hb:0<b) (hc:|c|≤D⁻¹) :
 Real.sqrt (8*Real.pi/D)/(2*Real.pi)*(Real.pi/Real.sqrt ((3/D)*((2+b)/D)+c^2/4)) ≥
 Real.sqrt (8*Real.pi)/(2*Real.sqrt (3*(2+b)+1/4))*Real.sqrt D := by
  have hnorm:0 < 3*(2+b)+1/4 := by positivity
  have hb' : 0< (3/D)*((2+b)/D)+c^2/4 := by positivity
  have hcs : c^2 ≤ (D⁻¹)^2 := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
  have hsq : (3/D)*((2+b)/D)+c^2/4 ≤ (3*(2+b)+1/4)/D^2 := by
    calc
      _ ≤ (3/D)*((2+b)/D)+(D⁻¹)^2/4 := by linarith
      _ = _ := by field_simp <;> ring
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_div hnorm.le,Real.sqrt_sq hd.le] at hs
  have hpi:=Real.pi_pos;have hD:=Real.sqrt_pos.mpr hd
  have h1:=Real.sqrt_pos.mpr hb';have h2:=Real.sqrt_pos.mpr hnorm
  have hk := (le_div_iff₀ hd).mp hs
  have hh : Real.sqrt D/Real.sqrt (3*(2+b)+1/4) ≤ 1/(Real.sqrt D*Real.sqrt ((3/D)*((2+b)/D)+c^2/4)) := by
    apply (div_le_div_iff₀ h2 (mul_pos hD h1)).mpr
    rw [←mul_assoc,Real.mul_self_sqrt hd.le,one_mul,mul_comm];exact hk
  rw [Real.sqrt_div (by positivity)]
  calc
    _ = (Real.sqrt (8*Real.pi)/2)*(Real.sqrt D/Real.sqrt (3*(2+b)+1/4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity : 0≤Real.sqrt (8*Real.pi)/2)
    _ = _ := by field_simp
#print axioms resonance_lower
end
end Flandrin