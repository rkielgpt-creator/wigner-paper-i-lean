module
public import FixedHermiteMultiplier
public import FixedCountTransfer

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Modes (d : ℕ) (H : Type*) [NormedAddCommGroup H] := lp (fun _ : Fin d → ℕ => H) 2

def packetModes (z : Fin d → ℂ) (f : H) : Modes d H := by
  let x := bargmann d (packetLp z)
  refine ⟨fun k => x k • f, ((‖f‖:ℂ) • x).memℓp.mono' ?_⟩
  intro k
  change ‖x k • f‖ ≤ ‖(‖f‖:ℂ) * x k‖
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_comm]

theorem packet_modes_apply (z : Fin d → ℂ) (f : H) (k : Fin d → ℕ) :
    packetModes z f k = (bargmann d (packetLp z)) k • f := rfl

theorem packet_inner (z w : Fin d → ℂ) (f g : H) :
    ⟪packetModes w g,packetModes z f⟫ = ⟪packetLp w,packetLp z⟫ * ⟪g,f⟫ := by
  rw [← (bargmann d).inner_map_map (packetLp w) (packetLp z),
    lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [packet_modes_apply,packet_modes_apply,inner_smul_left,inner_smul_right]
  rw [RCLike.inner_apply]
  ring

theorem packet_gram {α β : Type*} [Fintype α] [Fintype β]
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → H) (g : β → H) :
    ⟪∑ j, packetModes (w j) (g j),∑ i, packetModes (z i) (f i)⟫ =
      ∑ i, ∑ j, ⟪packetLp (w j),packetLp (z i)⟫ * ⟪g j,f i⟫ := by
  simp only [inner_sum,sum_inner,packet_inner]

theorem packet_parseval {α : Type*} [Fintype α] (z : α → Fin d → ℂ) (f : α → H) :
    ‖∑ i, packetModes (z i) (f i)‖^2 =
      (∑ i, ∑ j, ⟪packetLp (z j),packetLp (z i)⟫ * ⟪f j,f i⟫).re := by
  rw [← packet_gram,inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem packet_modes_rotated (s : Fin d → ℝ) (z : Fin d → ℂ) (k : Fin d → ℕ) :
    bargmann d (operator s (packetLp z)) k =
      eigen s k * bargmann d (packetLp z) k := by
  rw [packet_action,map_smul,bargmann_packet,bargmann_packet]
  let c : ℂ := Real.sqrt (gramMass d)
  change packetScalar s * (c * gammaCoeff (rotate s z) k) = eigen s k * (c * gammaCoeff z k)
  rw [mul_left_comm (eigen s k),rotate_coeff,mul_left_comm]

theorem packet_pair_series (s : Fin d → ℝ) (z w : Fin d → ℂ) (f g : H)
    (U : H ≃ₗᵢ[ℂ] H) :
    ⟪packetLp w, operator s (packetLp z)⟫ * ⟪g,U f⟫ =
      ∑' k, eigen s k * ⟪packetModes w g k,U (packetModes z f k)⟫ := by
  rw [← (bargmann d).inner_map_map (packetLp w) (operator s (packetLp z)),
    lp.inner_eq_tsum,← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [packet_modes_rotated,packet_modes_apply,packet_modes_apply,map_smul,
    inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

#print axioms packet_gram
#print axioms packet_parseval
#print axioms packet_pair_series
end Flandrin.FixedCount.Oscillator
