module
public import FixedOscillator
public import Bargmann

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

def phase (s : ℝ) (x : ℝ × ℝ) := Complex.exp (↑s * ((x.1:ℂ)^2+(x.2:ℂ)^2) * I)

theorem norm_phase (s : ℝ) (x : ℝ × ℝ) : ‖phase s x‖ = 1 := by
  have e : phase s x = Complex.exp (↑(s * (x.1^2+x.2^2)) * I) := by
    simp [phase]
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem phase_integrable (s : ℝ) (z w : ℂ) :
    Integrable (fun x => phase s x * phasePlane z w x) (volume.prod volume) :=
  (phasePlane_L1 z w).bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun x => (norm_phase s x).le)

theorem phase_integral (s : ℝ) (z w : ℂ) :
    (∫ x, phase s x * phasePlane z w x ∂volume.prod volume) =
      (Real.sqrt Real.pi:ℂ)/(1-s*I) * Complex.exp (2*z*conj w*cayley s) := by
  rw [integral_prod _ (phase_integrable s z w)]
  exact packet_oscillation s z w

variable {d : ℕ}

def rotate (s : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) := z i * cayley (s i)
def packetScalar (s : Fin d → ℝ) := ∏ i, (1 - s i * I)⁻¹

theorem phase_product (s : Fin d → ℝ) (x : PhaseX d) :
    (∏ i, phase (s i) (x i)) = Complex.exp (↑(quadraticWindow s x) * I) := by
  unfold phase quadraticWindow
  rw [← Complex.exp_sum]
  simp [Finset.sum_mul]

theorem packet_product (z w : Fin d → ℂ) (x : PhaseX d) :
    wignerPhase (packetLp z) (packetLp w) x = ∏ i, phasePlane (z i) (w i) (x i) := by
  unfold wignerPhase
  rw [wigner_hilbert _ _ _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl,
    ←wigner_hilbert _ _ _ _ (packetLp_ae z) (packetLp_ae w)]
  unfold packetVec
  rw [wignerN_product]
  rfl

theorem oscillator_integrable (s : Fin d → ℝ) (z w : Fin d → ℂ) :
    Integrable (fun x => Complex.exp (↑(quadraticWindow s x) * I) *
      wignerPhase (packetLp z) (packetLp w) x) (phaseVolume d) := by
  simp_rw [←phase_product,packet_product,← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => phase_integrable (s i) (z i) (w i))

theorem oscillator_packet (s : Fin d → ℝ) (z w : Fin d → ℂ) :
    (∫ x, Complex.exp (↑(quadraticWindow s x) * I) *
      wignerPhase (packetLp z) (packetLp w) x ∂phaseVolume d) =
      ⟪packetLp w, packetScalar s • packetLp (rotate s z)⟫ := by
  simp_rw [←phase_product,packet_product,← Finset.prod_mul_distrib]
  unfold phaseVolume
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))
      (fun (i:Fin d) (p:ℝ×ℝ) => phase (s i) p * phasePlane (z i) (w i) p)]
  simp_rw [phase_integral, div_eq_mul_inv]
  rw [inner_smul_right,packetLp_gram,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold packetScalar
  rw [mul_comm ((Real.sqrt Real.pi:ℂ)^d),mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  unfold rotate
  congr 1
  ring

#print axioms phase_integral
#print axioms oscillator_integrable
#print axioms oscillator_packet
end Flandrin.FixedCount.Oscillator
