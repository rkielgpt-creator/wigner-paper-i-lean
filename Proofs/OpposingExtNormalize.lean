module
public import OpposingExtInverse

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Flandrin.OpposingCutoff.Small Flandrin.OpposingCutoff
open scoped Real ContDiff

abbrev P (q : ℝ) (X Y : Four) := farP q (coord X) (coord Y)

theorem p_eq (q : ℝ) (X Y : Four) :
    squareNorm (P q X Y) = total X Y * quadP q (data X Y) := by
  have h := total_pos X Y
  have he : P q X Y = fun i => 1*coord X i+q*coord Y i := by
    ext i; simp [P,farP]
  rw [he,squareNorm_mix,coord_square,coord_square]
  dsimp only [quadP,data]
  field_simp

theorem b_eq (q k : ℝ) (X Y : Four) :
    squareNorm (farB 1 k (P q X Y) (coord Y)) = total X Y * quadB q k (data X Y) := by
  have h := total_pos X Y
  have hs : scalarProd (P q X Y) (coord Y) =
      scalarProd (coord X) (coord Y)+q*‖Y‖^2 := by
    rw [← coord_square]
    unfold P farP scalarProd squareNorm
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold farB
  rw [squareNorm_mix,coord_square,hs,p_eq]
  unfold quadB
  simp only [data]
  field_simp
  ring

theorem attenuation_eq (b : ℝ) (h : Vars) (X Y : Four) (z : ℝ) :
    Wide.exponent b h.2.1 1 (P h.1 X Y) (coord Y) (z,move b h z) =
      (total X Y:ℂ) * attenuation b ((h,data X Y),z) := by
  unfold Wide.exponent attenuation quadTerm
  dsimp only
  rw [p_eq,b_eq,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  ring

theorem phase_eq (b : ℝ) (h : Vars) (X Y : Four) {z : ℝ} (hz : z ∈ band) :
    farPhase b h.2.1 z (P h.1 X Y) (farB 1 (move b h z) (P h.1 X Y) (coord Y)) =
      total X Y * phase b ((h,data X Y),z) := by
  have ht := total_pos X Y
  have hm : 1/8 ≤ |h.2.1^2+z^2| :=
    (show 1/8 ≤ h.2.1^2+z^2 by nlinarith only [hz.1,sq_nonneg h.2.1,sq_nonneg (z-3/8)]).trans
      (le_abs_self _)
  rw [farPhase,p_eq,b_eq]
  dsimp only [phase,quadTerm]
  rw [Wide.reciprocal_eq (by norm_num) hm,show (data X Y).1 = (total X Y)⁻¹ by rfl]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem total_energy {q k : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hk : |k| ≤ 3) (X Y : Four) :
    total X Y ≤ 64 * (1+Wide.energy 1 k (P q X Y) (coord Y)) := by
  have ht := Wide.y_control one_pos hk (P q X Y) (coord Y)
  rw [coord_square] at ht
  have hx := squareNorm_lin_bound 1 (-q) (P q X Y) (coord Y)
  have he : (fun i => 1*P q X Y i + -q*coord Y i) = coord X := by
    ext i; simp [P,farP]
  rw [he,coord_square,coord_square] at hx
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hq' 2) (sq_nonneg ‖Y‖)
  unfold total Wide.energy
  unfold Wide.energy at ht
  linarith only [hx,ht,hh,squareNorm_nonneg (P q X Y),
    squareNorm_nonneg (farB 1 k (P q X Y) (coord Y))]

#print axioms p_eq
#print axioms b_eq
#print axioms attenuation_eq
#print axioms phase_eq
#print axioms total_energy
end Wigner.Opposing.Tube.Ext
