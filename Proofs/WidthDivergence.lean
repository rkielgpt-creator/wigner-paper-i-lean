module
public import ResponsePeak

@[expose] public section
namespace Flandrin
open Real
noncomputable section
theorem widthD_ge {r:ℝ} (h:1≤r) : 1≤widthD r := by
  unfold widthD
  have hh:1≤r^4:=one_le_pow₀ h
  linarith [sq_nonneg ((r⁻¹)^2),pow_nonneg (by positivity : 0≤r⁻¹) 4]
theorem divergent_width {d:ℕ} (hd:5≤d) {C g:ℝ} (hC:0<C) (hg:0<g) (m:ℝ) :
 ∃r:ℝ,1≤r ∧ m<C*(g*Real.sqrt (widthD r))^d/(widthD r)^2 := by
  let B:=C*g^d
  have hB:0<B:=mul_pos hC (pow_pos hg d)
  let r:=max 1 (m/B+1)
  have hr:1≤r:=le_max_left _ _
  have hr2:m/B<r:=lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hbr:m<B*r:=by simpa [mul_comm] using (div_lt_iff₀ hB).mp hr2
  let D:=widthD r
  have hD:1≤D:=widthD_ge hr
  have hsq:1≤Real.sqrt D := by simpa using Real.sqrt_le_sqrt hD
  have hrd:r≤Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    have ht:=pow_le_pow_right₀ hr (show 2≤4 by decide)
    exact ht.trans (le_add_of_nonneg_right (pow_nonneg (by positivity : 0≤r⁻¹) 4))
  have H : D^2*Real.sqrt D ≤ (Real.sqrt D)^d := by
    calc
      _ = (Real.sqrt D)^5 := by rw [show (Real.sqrt D)^5=((Real.sqrt D)^2)^2*Real.sqrt D by ring,Real.sq_sqrt (by linarith)]
      _ ≤ _ := pow_le_pow_right₀ hsq hd
  use r,hr
  rw [mul_pow,←mul_assoc C];change m<B*(Real.sqrt D)^d/D^2
  apply (lt_div_iff₀ (by positivity : 0<D^2)).mpr
  calc
   _ < B*r*D^2 := mul_lt_mul_of_pos_right hbr (by positivity)
   _ ≤ B*(D^2*Real.sqrt D) := by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrd (sq_nonneg D)) hB.le]
   _ ≤ _ := mul_le_mul_of_nonneg_left H hB.le
#print axioms divergent_width
end
end Flandrin