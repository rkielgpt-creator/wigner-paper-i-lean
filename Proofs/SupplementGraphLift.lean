module
public import SupplementGraphNormalization

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {L : Mat d}

def scaleLift (d : ℕ) (a : ℂ) (ha : ‖a‖ = 1) : Lift d :=
  LinearIsometryEquiv.ofSurjective (show PhysicalH d →ₗᵢ[ℂ] PhysicalH d from
    { toFun := fun x => a • x
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun b x => smul_comm _ _ _
      norm_map' := fun v => by change ‖a • v‖ = _; rw [norm_smul,ha,one_mul] })
    (fun v => ⟨a⁻¹ • v,smul_inv_smul₀ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)) v⟩)

def factor (L : Mat d) := Real.sqrt |(1 + paperJ d * L).det|

structure Calibrated (L : Mat d) (U : Lift d) : Prop where
  symmetric : L.IsSymm
  regular : IsUnit (1-paperJ d * L).det
  cov : Covers U (cayley L)⁻¹
  packet : ∀ z w, (factor L:ℂ) * element L z w = matrixElement U z w

theorem calibrated_exists (hl : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) :
    ∃ U : Lift d, Calibrated L U := by
  obtain ⟨U,c,hu,he⟩ := element_lift hl hi
  let a := (factor L:ℂ) * c
  have ha : ‖a‖ = 1 := scalar_norm hl hi hu he
  refine ⟨U.trans (scaleLift d a ha),hl,hi,?_,?_⟩
  · intro F G x
    change wg (a • U F) (a • U G) x = _
    rw [←hu]
    unfold wg
    rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
        wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
        map_smul,inner_smul_left,inner_smul_right,←mul_assoc (conj a),conj_mul',
        ha,ofReal_one,one_pow,one_mul]
  · intro z w
    change _ = ⟪packetLp w,a • U (packetLp z)⟫
    rw [he,inner_smul_right,←mul_assoc]
    rfl

def physical (L : Mat d) : Lift d :=
  open Classical in if h : L.IsSymm ∧ IsUnit (1-paperJ d * L).det then
    (calibrated_exists h.1 h.2).choose else LinearIsometryEquiv.refl ℂ _

theorem physical_calibrated (hl : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) :
    Calibrated L (physical L) := by
  unfold physical
  split
  · exact (calibrated_exists hl hi).choose_spec
  · rename_i h; exact (h ⟨hl,hi⟩).elim

#print axioms calibrated_exists
end Flandrin.Graph
