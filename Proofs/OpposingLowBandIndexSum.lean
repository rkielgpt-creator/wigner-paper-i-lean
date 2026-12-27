module
public import OpposingLowBandFiber

@[expose] public section

/-! At fixed 2i+3j the input scale is M4^(i+j) and the output index
is 3(i+j)−(2i+3j). This permits a square sum on the entire strip
(Mq)²ρ³ ≤ 1, including the endpoint where the mass is of order one. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {M D B C : ℝ} {J : Finset Triple} {I : Finset ℤ} {s : ℤ}

theorem band_output_root (hs : ∀ p ∈ J, bandIndex p = s) (hi : ∀ p ∈ J, p.1 ∈ I)
    (v : ℤ → positiveEnergy) :
    √(∑ k ∈ J.image bandInput, ‖v (3*k-s)‖^2) ≤ √(∑ i ∈ I, ‖v i‖^2) := by
  apply Real.sqrt_le_sqrt
  let f := fun k : ℤ => 3*k-s
  have hf : Function.Injective f := by
    intro x y he
    unfold f at he; omega
  have h : (J.image bandInput).image f ⊆ I := by
    intro i h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    rw [show f (bandInput p) = p.1 from by
      unfold f; rw [← hs p hp,band_output_index]]
    exact hi p hp
  have hx := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖v i‖^2) h
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hf.injOn] at hx
  exact hx

theorem band_fixed_index {P : ℤ → Operator ℝ} (hp : Bessel P B)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hs : ∀ p ∈ J, bandIndex p = s)
    (hi : ∀ p ∈ J, p.1 ∈ I) (hm : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ D)
    (v : ℤ → positiveEnergy) (f : positiveEnergy) {F : Triple → ℂ}
    (hF : ∀ p ∈ J, ‖F p‖ ≤ C * bandMass (dyadicParams M p) *
      (‖v p.1‖ * ‖P (bandInput p) (f:Data ℝ)‖)) :
    ‖∑ p ∈ J, F p‖ ≤
      D*gridCost*C*(√(∑ i ∈ I, ‖v i‖^2) * (B*‖f‖)) := by
  have := gridCost_pos
  refine sum_group_bounds J bandInput F
    (fun k => ‖v (3*k-s)‖ * ‖P k (f:Data ℝ)‖) (by positivity) ?_ ?_
  · exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul (band_output_root hs hi v) (hp.root _ (f:Data ℝ))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro k _
  rw [mul_assoc (D*gridCost)]
  refine band_form_fiber (M:=M) (s:=s) (k:=k) hD (by positivity)
    (fun p h => hs p (Finset.mem_filter.mp h).1) (fun p h => (Finset.mem_filter.mp h).2)
    (fun p h => hm p (Finset.mem_filter.mp h).1) ?_
  intro p h
  obtain ⟨hm,hk⟩ := Finset.mem_filter.mp h
  refine (hF p hm).trans_eq ?_
  rw [← hk,← hs p hm,band_output_index]
  ring

end Flandrin.OpposingTemporal.Stationary.Low
