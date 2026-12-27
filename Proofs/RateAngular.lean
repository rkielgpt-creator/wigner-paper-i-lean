module
public import RateUniform

@[expose] public section

/-! The uniform bound on the squared cross-Wigner coefficient with the
low-mode action clipped at the prescribed exponential rate. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Wigner.Strip

theorem angular_gain_clipped {U V W s σ g : ℝ} (hs : 0 < s)
    (hc : s < critical) (hσ : s < σ) (hU : 0 < U) (hu : U < V) (hw : V < W)
    (hg : g ≤ V * gamma s) :
    ∃ d δ κ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < κ ∧ 0 < exp (-2*(σ-s)) ∧
      exp (-2*(σ-s)) < 1 ∧
      ∀ (n m : ℕ) (h : ℝ) (z : ℂ), n ≤ m → 0 < h → 2*((n:ℝ)*h) ≤ U → W ≤ ‖z‖ ^ 2 →
      d * ‖cross h z n m‖ ^ 2 * exp (-2*σ) ^ (m-n) ≤
        ((π*h)^2)⁻¹ * exp (-2 * (((min (cost U (n*h)) g + cost U (m*h))/2 +
          δ + κ*(‖z‖ ^ 2 - W)) / h)) * exp (-2*(σ-s)) ^ (m-n) := by
  obtain ⟨r,δ,hr,hδ,H⟩ := uniform_cost hs hc hU hu hw hg
  have h1 := sub_pos.mpr (decay.below_one (show 0 < 2*r by positivity))
  have h2 := decay.below_one (sub_pos.mpr hσ)
  have hκ := pow_pos (sub_pos.mpr (decay.below_one hr)) 2
  refine ⟨1-decay.E (2*r),δ,(1-decay.E r)^2,h1,hδ,hκ,exp_pos _,h2,?_⟩
  intro n m h z hn hh hcut hz
  have hab : (n:ℝ)*h ≤ (m:ℝ)*h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.le
  obtain ⟨t,u,ht,hu',hg'⟩ := H _ _ (by positivity) hab hcut
  have h4 := cross_mehler hh z n m t u (hr.trans_le ht) (hr.trans_le hu')
  rw [decay.weight_power, decay.weight_power, ← decay.add] at h4
  have h5 := decay.anti (show 2*r ≤ t+u by linarith only [ht,hu'])
  have h6 := sub_le_sub_left h5 (1:ℝ)
  have h7 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖cross h z n m‖))
    (decay.pos ((n:ℝ)*t+(m:ℝ)*u)).le
  have h8 := le_trans h7 h4
  have h9 := Wigner.Strip.Decay.angular_exponent (σ:=σ) hn hh hz
    (decay.pair_uniform hr ht hu').2 ((sub_le_iff_le_add).mpr hg')
  have h10 := decay.shifted_estimate (by positivity) h8 h9
  rw [decay.add,←mul_assoc,← decay.weight_power,← decay.weight_power] at h10
  exact h10

end Wigner.Fock.Rate
