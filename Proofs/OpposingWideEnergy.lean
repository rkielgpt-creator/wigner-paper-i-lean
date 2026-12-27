module
public import OpposingWideBox
public import WignerOpposingTubeGaussianJetsDot
public import WignerOpposingTubeAngularDampingDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open scoped Real ContDiff

def energy (K k : ℝ) (P Y : Fin 4 → ℝ) : ℝ :=
  squareNorm P + squareNorm (farB K k P Y)

def size (K Q : ℝ) : ℝ := (2+K)^3*(1+Q)

theorem energy_nonneg (K k : ℝ) (P Y : Fin 4 → ℝ) : 0 ≤ energy K k P Y :=
  add_nonneg (squareNorm_nonneg _) (squareNorm_nonneg _)

theorem y_control {K k : ℝ} (hK : 0 < K) (hk : |k| ≤ 3) (P Y : Fin 4 → ℝ) :
    squareNorm Y ≤ 2*(2+K)^2 * (1+energy K k P Y) := by
  have hp := squareNorm_nonneg P
  have hv := squareNorm_nonneg (farB K k P Y)
  have ht : (K*k/2)^2 ≤ 9/4*(2+K)^2 := by
    have hk₂ := pow_le_pow_left₀ (abs_nonneg k) hk 2
    rw [sq_abs] at hk₂
    nlinarith only [mul_le_mul_of_nonneg_left hk₂ (sq_nonneg K),hK.le]
  have hv' := le_mul_of_one_le_left hv (show 1 ≤ (2+K)^2 by nlinarith)
  unfold energy
  linarith only [(far_quadratic K k P Y).2,hv,hv',mul_le_mul_of_nonneg_right ht hp,
    mul_nonneg (sq_nonneg (2+K)) hp,sq_nonneg (2+K)]

theorem coefficient_control {K k : ℝ} (hK : 0 < K) (hk : |k| ≤ 3) (P Y : Fin 4 → ℝ) :
    let T := size K (energy K k P Y)
    squareNorm P ≤ T ∧ K^2*squareNorm P ≤ T ∧ squareNorm Y ≤ 2*T ∧
      |K*scalarProd P Y| ≤ 2*T := by
  intro T
  have h₀ := energy_nonneg K k P Y
  have hp := squareNorm_nonneg P
  have h := y_control hK hk P Y
  have ht : 1 ≤ (2+K)^2 := by nlinarith
  have hx : 1 ≤ 2+K := by linarith
  have ha : 1+energy K k P Y ≤ T :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx)
  have hp' : squareNorm P ≤ 1+energy K k P Y := by
    unfold energy
    linarith only [squareNorm_nonneg (farB K k P Y)]
  have hy : squareNorm Y ≤ 2*T := by
    unfold T size
    rw [←mul_assoc]
    exact h.trans (by gcongr; norm_num)
  have hp'' : K^2*squareNorm P ≤ T :=
    mul_le_mul ((pow_le_pow_left₀ hK.le (show K ≤ 2+K by linarith) 2).trans
      (pow_le_pow_right₀ hx (by norm_num : (2:ℕ) ≤ 3))) hp' hp (by positivity)
  have hm := squareNorm_nonneg (fun i => K*P i + (-1:ℝ)*Y i)
  have hn := squareNorm_nonneg (fun i => K*P i + (1:ℝ)*Y i)
  rw [squareNorm_mix] at hm hn
  refine ⟨hp'.trans ha,hp'',hy,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [hp,hp',ha,hy,hp'',hm,hn]

theorem position_control {K k q : ℝ} (hK : 0 < K) (hk : |k| ≤ 3)
    (hq : 0 < q) (hq' : q ≤ 1) (X Y : Four) :
    let Q := energy K k (farP q (coord X) (coord Y)) (coord Y)
    (1+‖X‖^2)^3 * (1+‖Y‖^2)^3 ≤ 8^6 * (2+K)^12 * (1+Q)^6 := by
  intro Q
  let P := farP q (coord X) (coord Y)
  let t := (2+K)^2*(1+Q)
  have hv := squareNorm_nonneg (farB K k P (coord Y))
  have hp := squareNorm_nonneg P
  have hQ : 0 ≤ Q := energy_nonneg _ _ _ _
  have ht : 1+Q ≤ t := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith : 1 ≤ 2+K))
  have hy := y_control hK hk P (coord Y)
  rw [coord_square,mul_assoc] at hy
  change ‖Y‖^2 ≤ 2*t at hy
  have hx := squareNorm_lin_bound 1 (-q) P (coord Y)
  have he : (fun i => 1*P i + -q*coord Y i) = coord X := by
    ext i
    simp [P,farP]
  rw [he,coord_square,coord_square] at hx
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hq' 2) (sq_nonneg ‖Y‖)
  have heq : Q = squareNorm P + squareNorm (farB K k P (coord Y)) := rfl
  have h₁ : 1+‖X‖^2 ≤ 8*t := by linarith only [hx,hm,hy,heq,hv,ht,hQ]
  have h₂ : 1+‖Y‖^2 ≤ 8*t := by linarith only [hy,ht,hQ]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by unfold t; positivity)).trans_eq ?_
  unfold t
  ring

#print axioms energy_nonneg
#print axioms y_control
#print axioms coefficient_control
#print axioms position_control
end Wigner.Opposing.Tube.Wide
