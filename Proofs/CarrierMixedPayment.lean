module
public import CarrierMixed
public import CarrierMixtureFubini
public import CorrelationTest

@[expose] public section

/-! Continuous variation of a packet with its position in physical L². -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Wigner.Oval Wigner.Fock

theorem modPacket_toLp_continuous {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Continuous (fun y : ℝ => (modPacket σ y m).toLp 2 (volume : Measure ℝ)) := by
  let u := flatGaussianWave (σ^2) (pow_pos hσ 2) 0 (σ^2*m)
  have he (y : ℝ) :
      flatGaussianWave (σ^2) (pow_pos hσ 2) y (σ^2*m) = shifted u (-y) := by
    have hh := pow_pos hσ 2
    have hs := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp
      (flatGaussian_memLp hh 0 (σ^2*m)).coeFn_toLp
    apply Lp.ext
    refine (flatGaussian_memLp hh y (σ^2*m)).coeFn_toLp.trans ?_
    filter_upwards [shifted_ae u (-y),hs] with q hq hq'
    change u (q + -y) = flatGaussian (σ^2) 0 (σ^2*m) (q + -y) at hq'
    rw [hq,hq']
    simp [flatGaussian,sub_eq_add_neg]
  simp only [modPacket_toLp,centeredCarrier,dite_eq_left hσ,he]
  exact (continuous_const (y:=(↑((√(√(π*σ^2)))⁻¹):ℂ))).smul
    ((shifted_continuous u).comp continuous_neg)

theorem modPacket_mixture_scale {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    (↑(√(√(a/M))) : ℂ)⁻¹ = ↑((M/a)^(1/4:ℝ)) := by
  rw [← Complex.ofReal_inv,← Real.sqrt_inv,← Real.sqrt_inv,inv_div,sqrt_eq_rpow,
    sqrt_eq_rpow,← Real.rpow_mul (div_pos hM ha).le]
  norm_num

#print axioms modPacket_toLp_continuous
#print axioms modPacket_mixture_scale
end Wigner.NegativeCorrection
end

/-!
Lemma 3.4. Uniform exponential decay for the opposite-frequency pair.
The moving negative basis is used only through its normalized matrix
and the L² representation of its elements as Gaussian mixtures.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real MeasureTheory Set Wigner.Fock
open scoped ComplexConjugate SchwartzMap

/-- Pass from the normalized L² representation to a pairing against
an arbitrary Gaussian of the same width. -/
theorem modPacket_mixture_identity (f : ℝ → ℝ) {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {e : 𝓢(ℝ,ℂ)} {w : ℝ → ℂ} (hw : Continuous w)
    (he : e.toLp 2 (volume : Measure ℝ) =
      (↑(√(√(a/M))) : ℂ)⁻¹ • ∫ y in Icc (-a) a,
        w y • (modPacket (√(a/M)) y 0).toLp 2 (volume : Measure ℝ))
    (x m : ℝ) :
    subgraphForm f (modPacket (√(a/M)) x m) e =
      ↑((M/a)^(1/4:ℝ)) * ∫ y in Icc (-a) a,
        conj (w y) * subgraphForm f (modPacket (√(a/M)) x m) (modPacket (√(a/M)) y 0) := by
  have hs := sqrt_pos.mpr (div_pos ha hM)
  rw [modPacket_mixture_scale ha hM] at he
  exact subgraph_mixture_identity f (a:=a) (ρ:=(M/a)^(1/4:ℝ)) (e:=e)
    (φ:=fun y => modPacket (√(a/M)) y 0)
    (p:=modPacket (√(a/M)) x m) (C:=1) (modPacket_toLp_continuous hs 0)
    hw he (fun y _ => (modPacket_mass hs y 0 x m).le)

/-- The bound W may depend on the position scale a, whereas the final
rate 1/512 is independent of the scale, the index and the graph. -/
theorem pairingG_of_moving_basis {f : ℝ → ℝ} {k : ℕ} (hf : Continuous f)
    (hk : IndexLE (subgraphForm f) k)
    (hmove : ∀ᶠ a : ℝ in atTop, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ M : ℝ in atTop,
      ∃ (e : Fin k → 𝓢(ℝ,ℂ)) (w : Fin k → ℝ → ℂ),
        (∀ i j, subgraphForm f (e i) (e j) = if i = j then -1 else 0) ∧
        (∀ i, Continuous (w i)) ∧
        (∀ i, (∫ y in Icc (-a) a, ‖w i y‖) ≤ W) ∧
        (∀ i, (e i).toLp 2 (volume : Measure ℝ) =
          (↑(√(√(a/M))) : ℂ)⁻¹ • ∫ y in Icc (-a) a,
            w i y • (modPacket (√(a/M)) y 0).toLp 2 (volume : Measure ℝ))) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      ∀ x l : ℝ, |x| ≤ 2*a → |l| ≤ M/2 →
        ‖pairingG f (√(a/M)) M x l‖ ≤ exp (-(1/512)*a*M) := by
  filter_upwards [eventually_gt_atTop 0,hmove,pairingG_diagonal_decay hf,
    modPacket_mixed_decay hf] with a ha hmove' hd hm
  obtain ⟨W,hW,hevent⟩ := hmove'
  have hpay := subgraph_packet_decay hk (A:=4) (c:=1/128) (by norm_num) hW (by norm_num) ha
  filter_upwards [eventually_gt_atTop 0,hevent,hd,hm,hpay] with M hM he hdiag hmix h
  obtain ⟨e,w,hn,hw,hb,hr⟩ := he
  have hs := sqrt_pos.mpr (div_pos ha hM)
  intro x l hx hl
  obtain ⟨hu,hv⟩ := hdiag x l hx hl
  rw [← modPacket_pair hf hs M x l,show (1/512:ℝ) = 1/128/4 by norm_num]
  refine h e (modPacket (√(a/M)) x (l+M)) (modPacket (√(a/M)) x (l-M))
    (fun y => modPacket (√(a/M)) y 0) w hn
    (fun i => (hw i).continuousOn.integrableOn_compact isCompact_Icc) hb ?_ ?_ ?_
    (fun y hy => (hmix x l hx hl y hy).1) (fun y hy => (hmix x l hx hl y hy).2)
  · intro p hp i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact modPacket_mixture_identity f ha hM (hw i) (hr i) x (l+M)
    · exact modPacket_mixture_identity f ha hM (hw i) (hr i) x (l-M)
  · rw [modPacket_diagonal hf hs]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [mul_pos ha hM])) (by norm_num))
  · rw [modPacket_diagonal hf hs]
    exact hv

#print axioms modPacket_mixture_identity
#print axioms pairingG_of_moving_basis
end Wigner.NegativeCorrection
