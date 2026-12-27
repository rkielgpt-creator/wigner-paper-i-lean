module
public import FixedBooleanPacket
public import FixedCountNull

@[expose] public section

/-! A zero defining function gives the false strict inequality everywhere.
Lowering just this threshold by one lets us treat constant and nonconstant
cuts in one statement, including arbitrary Boolean combinations. -/
noncomputable section
namespace Flandrin.FixedCount.FlatData
open MeasureTheory

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {d n : ℕ}
    (D : FlatData ι n) (a : Fin d → ι → ℝ) (θ : ι → ℝ)

theorem normalPattern_regular :
    ∃ η : ι → ℝ, (∀ φ, D.normalPattern a θ φ = D.normalPattern a η φ) ∧
      ∀ᵐ x ∂phaseVolume (d+n), ∀ i, η i + D.normalPolynomial a i x ≠ 0 := by
  classical
  let zeroRow (i : ι) := ∀ x, θ i + D.normalPolynomial a i x = 0
  let η (i : ι) := if zeroRow i then θ i - 1 else θ i
  refine ⟨η,?_,?_⟩
  · intro φ
    have h (i : ι) (x : PhaseX (d+n)) :
        (0 < θ i + D.normalPolynomial a i x) ↔ (0 < η i + D.normalPolynomial a i x) := by
      by_cases hi : zeroRow i
      · simp only [η,ite_eq_left hi]
        constructor <;> intro H <;> linarith [hi x]
      · simp [η,hi]
    ext x
    simp only [normalPattern,Set.mem_ofPred_eq,h]
  · apply ae_all_iff.mpr
    intro i
    by_cases hi : ∃ x y, D.normalPolynomial a i x ≠ D.normalPolynomial a i y
    · let S : Finset ι := {i}
      have hh : ∀ j : ↥S, ∃ x y,
          (D.restrictCuts S).normalPolynomial (fun l k => a l k.val) j x ≠
            (D.restrictCuts S).normalPolynomial (fun l k => a l k.val) j y := by
        rintro ⟨j,hj⟩
        have : j = i := Finset.mem_singleton.mp hj
        subst j
        exact hi
      filter_upwards [(D.restrictCuts S).normalPolynomial_ne_ae
        (fun l j => a l j.val) (fun j => η j.val) hh] with x hx
      exact hx ⟨i,Finset.mem_singleton_self i⟩
    · push Not at hi
      refine ae_of_all _ fun x => ?_
      by_cases hz : zeroRow i
      · simp only [η,ite_eq_left hz]
        linarith [hz x]
      · simp only [η,ite_eq_right hz]
        exact fun hx => hz fun y => by rw [hi y x,hx]

theorem gaussian_boolean_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (φ : (ι → Bool) → Prop)
    (c : α → ℂ) (e : β → ℂ) (z : α → Fin (d+n) → ℂ) (w : β → Fin (d+n) → ℂ) :
    ‖∫ x in D.normalPattern a θ φ, wignerPhase (∑ i, c i • packetLp (z i))
        (∑ j, e j • packetLp (w j)) x ∂phaseVolume (d+n)‖ ≤
      4^Fintype.card ι * B * ‖∑ i, c i • packetLp (z i)‖ * ‖∑ j, e j • packetLp (w j)‖ := by
  obtain ⟨η,he,hn⟩ := D.normalPattern_regular a θ
  rw [he φ,gaussian_sum_eq c z,gaussian_sum_eq e w]
  exact D.packet_boolean_bound a η hB h ha hn φ _ _ _ _
    (fun _ _ => scaled_packet_integrable _ _ _ _)

#print axioms normalPattern_regular
#print axioms gaussian_boolean_bound
end Flandrin.FixedCount.FlatData
