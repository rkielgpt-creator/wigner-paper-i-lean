module
public import GenericStripBaire
public import GenericStripAdmissible

@[expose] public section

/-! The two analytic inputs of the category argument, instantiated at the
physical radial bodies and their actual Wigner masses. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Set Real Filter Topology MeasureTheory Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior
open scoped Pointwise

variable {s : ℝ} {symm boundary : Prop}

theorem polar_formula (hs : 0 < s) : PolarFormula s symm boundary := by
  intro P R hR f
  obtain ⟨hK,_,_,hm,_⟩ := generic_admissible_body hs P.periodic P.holomorphic P.polar
  exact congrArg Complex.re
    ((hm.smul hR).integral (hK.smul R) (wignerLp_continuous zero_lt_one f f)).symm

theorem approximation (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    Approximation s symm boundary := by
  intro P N ε hε
  have h : GenericStripAdmissible s P.F :=
    ⟨P.bounded,P.periodic,P.holomorphic,P.real_on_real,P.polar⟩
  obtain ⟨G,R,hG,hR,he,hp,hc,_,hw⟩ := h.nearby_violation hs hs' N hε
  let Q : StripProfile s symm boundary :=
    ⟨G,hG.bounded,hG.periodic,hG.holomorphic,hG.real_on_real,hG.polar,
      fun h t => hp t (P.half h t), fun h => hc _ (P.extend h)⟩
  obtain ⟨_,_,_,_,_,f,hf,hphys⟩ := hw
  exact ⟨Q,fun z hz => he z hz.le,R,hR,f,hf,hphys⟩

/-- Both parameters may be chosen independently. The Baire property is needed
only for density of the infinite intersection of open dense sets. -/
theorem generic (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    let late := {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      ∃ f, ‖f‖ = 1 ∧ 1 < mass P R f}
    let sharp := {P : StripProfile s symm boundary | ∀ R, 0 < R →
      ∀ f, ‖f‖ = 1 → mass P R f ≤ 1}
    IsGδ late ∧ late ∈ residual (StripProfile s symm boundary) ∧
      (BaireSpace (StripProfile s symm boundary) → Dense late) ∧
      IsClosed sharp ∧ IsNowhereDense sharp :=
  generic_of_approximation hs (polar_formula hs) (approximation hs hs')

#print axioms polar_formula
#print axioms approximation
#print axioms generic
end Wigner.Oval.StripProfile
