module
public import StripProfileComplete

@[expose] public section

/-! Theorem 8.1. Density in each of the four spaces with the open-strip norm. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock

variable {s : ℝ} {symm boundary : Prop}

def Ambient.admissible (s : ℝ) (symm boundary : Prop) : Set (Ambient s symm boundary) :=
  {P | GenericPolarMargin P.F 0}

theorem Ambient.isOpen_admissible (symm boundary : Prop) (hs : 0 < s) :
    IsOpen (admissible s symm boundary) := by
  apply Metric.isOpen_iff.mpr
  intro P hP
  obtain ⟨c, ε, hc, hε, he⟩ := generic_polar_open hs P.periodic P.holomorphic hP
  refine ⟨ε, hε, ?_⟩
  intro Q hQ
  apply GenericPolarMargin.mono (he Q.F Q.holomorphic ?_) hc.le
  intro z hz
  rw [← dist_eq_norm]
  exact (Q.dist_apply P z hz).trans (Metric.mem_ball.mp hQ).le

/-- The isometry keeps the representative itself, including all off-strip values.
Thus no separation axiom or choice of extension is needed. -/
def admissibleEquiv (s : ℝ) (symm boundary : Prop) :
    (Ambient.admissible s symm boundary) ≃ᵢ StripProfile s symm boundary where
  toFun P := ⟨P.val.F, P.val.bounded, P.val.periodic, P.val.holomorphic, P.val.real_on_real,
    P.property, P.val.half, P.val.extend⟩
  invFun Q := ⟨⟨Q.F,Q.bounded,Q.periodic,Q.holomorphic,Q.real_on_real,Q.half,Q.extend⟩,Q.polar⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ => rfl

theorem baire (symm boundary : Prop) (hs : 0 < s) :
    BaireSpace (StripProfile s symm boundary) := by
  let _ := Ambient.complete symm boundary hs
  let _ := (Ambient.isOpen_admissible symm boundary hs).baireSpace
  exact (admissibleEquiv s symm boundary).toHomeomorph.baireSpace

/-- Arbitrarily late violations form a dense Gδ, while the profiles with the
unit bound at every positive scale form a closed nowhere dense set. -/
theorem generic_dense (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    let late := {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      ∃ f, ‖f‖ = 1 ∧ 1 < mass P R f}
    let sharp := {P : StripProfile s symm boundary | ∀ R, 0 < R →
      ∀ f, ‖f‖ = 1 → mass P R f ≤ 1}
    IsGδ late ∧ late ∈ residual (StripProfile s symm boundary) ∧ Dense late ∧
      IsClosed sharp ∧ IsNowhereDense sharp := by
  obtain ⟨hg,hr,hd,hc,hn⟩ := generic symm boundary hs hs'
  exact ⟨hg,hr,hd (baire symm boundary hs),hc,hn⟩

#print axioms Ambient.complete
#print axioms baire
#print axioms generic_dense
end Wigner.Oval.StripProfile
