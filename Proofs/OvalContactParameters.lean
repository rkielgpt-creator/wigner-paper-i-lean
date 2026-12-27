module
public import OvalContactNormalization

@[expose] public section

/-! Convexity and arithmetic for the normalized contact. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock

theorem affinePhase_preimage_convex {K : Set ℂ} (hK : Convex ℝ K)
    (w : ℂ) (t s : ℝ) : Convex ℝ (affinePhase w t s ⁻¹' K) := by
  intro x hx y hy a b ha hb hab
  have h := hK hx hy ha hb hab
  change affinePhase w t s (a • x + b • y) ∈ K
  change a • affinePhase w t s x + b • affinePhase w t s y ∈ K at h
  convert h using 1
  have hS : phaseSqueeze s (a • x + b • y) =
      a • phaseSqueeze s x + b • phaseSqueeze s y := by
    apply Complex.ext <;> simp [phaseSqueeze] <;> ring
  unfold affinePhase
  rw [hS,map_add,map_smul,map_smul,smul_add,smul_add]
  have hw : a • w + b • w = w := by rw [← add_smul,hab,one_smul]
  calc
    _ = w + (a • planeRotation t (phaseSqueeze s x) +
        b • planeRotation t (phaseSqueeze s y)) := rfl
    _ = (a • w + b • w) + (a • planeRotation t (phaseSqueeze s x) +
        b • planeRotation t (phaseSqueeze s y)) := by rw [hw]
    _ = _ := by abel

theorem exists_contact_index {l c b : ℝ} (hl : 0 < l) (hc : 0 < c) :
    ∃ p : ℕ, 0 < p ∧ |b| ≤ (p:ℝ)/2 ∧ 1 ≤ c*(p:ℝ) ∧
      0 < (√(p:ℝ))⁻¹ ∧ 2*(√(p:ℝ))⁻¹ ≤ l ∧
      (((√(p:ℝ))⁻¹)^2)⁻¹ = (p:ℝ) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 1 (max (2*|b|) (max (1/c) ((2/l)^2))))
  have hp1 : (1:ℝ) < p := (le_max_left _ _).trans_lt hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp1
  have hp' : 0 < p := by exact_mod_cast hp0
  have hb : 2*|b| ≤ (p:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hp.le
  have hc' : 1/c ≤ (p:ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp.le
  have hr : (2/l)^2 ≤ (p:ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp.le
  have hs : 0 < √(p:ℝ) := sqrt_pos.2 hp0
  have he : 2/l ≤ √(p:ℝ) := (le_sqrt (by positivity) hp0.le).2 hr
  refine ⟨p,hp',by linarith,(div_le_iff₀ hc).1 hc' |>.trans_eq (mul_comm _ _),inv_pos.2 hs,?_,?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hs]
    exact ((div_le_iff₀ hl).1 he).trans_eq (mul_comm _ _)
  · rw [inv_pow,inv_inv,Real.sq_sqrt hp0.le]

#print axioms affinePhase_preimage_convex
#print axioms exists_contact_index
end Wigner.Oval
