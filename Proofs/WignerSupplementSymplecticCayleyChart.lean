module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import SupplementGraphStripAnalytic
public import CompareClip

@[expose] public section

/-!
Symmetric matrices give real analytic coordinates on the open part
of the symplectic group where the sum with the identity is invertible.
We use the same Cayley transform as the physical comparison.
-/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Filter Matrix Metric Set
open scoped Topology Matrix.Norms.Operator

variable {d : ℕ}

/-- The linear coordinate space, including the zero-dimensional case. -/
def spSymmetricSpace (d : ℕ) : Submodule ℝ (Mat d) where
  carrier := {L | L.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun h k => Matrix.IsSymm.add h k
  smul_mem' := fun c _ h => Matrix.IsSymm.smul h c

/-- Projection to the symmetric coordinate space. -/
def spProjection (d : ℕ) : Mat d →L[ℝ] spSymmetricSpace d :=
  ((1/2 : ℝ) • (ContinuousLinearMap.id ℝ (Mat d) + matTranspose d)).codRestrict
    (spSymmetricSpace d) (fun L => (Matrix.isSymm_add_transpose_self L).smul (1/2 : ℝ))

def spCoordinates (S : SpGroup d) : spSymmetricSpace d :=
  spProjection d (cayleyChart S.val)

theorem spCoordinates_val {S : SpGroup d} (h : IsUnit (S.val+1).det) :
    (spCoordinates S).val = cayleyChart S.val :=
  symChart_eq S.property h

theorem spCoordinates_one (d : ℕ) : spCoordinates (1 : SpGroup d) = 0 := by
  change spProjection d (cayleyChart (1 : Mat d)) = 0
  simp [cayleyChart]

theorem spImage_continuousOn {E : Type*} [TopologicalSpace E]
    {s : Set E} {F : E → Mat d} (hc : ContinuousOn F s)
    (hs : ∀ x ∈ s, F x ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    ContinuousOn (fun x => spImage (F x)) s := by
  apply (sp_closed d).isEmbedding.isInducing.continuousOn_iff.mpr
  exact hc.congr fun x hx => spImage_val (hs x hx)

theorem spCayley_analytic {L : Mat d} (h : IsUnit (1 - paperJ d * L).det) :
    AnalyticAt ℝ (@cayley d) L := by
  have hj : AnalyticAt ℝ (fun A : Mat d => paperJ d * A) L :=
    analyticAt_const.mul analyticAt_id
  have hi : AnalyticAt ℝ (fun A : Mat d => 1 - paperJ d * A) L :=
    analyticAt_const.sub hj
  exact (analytic_inv_matrix hi h).mul (analyticAt_const.add hj)

theorem spCayleyChart_analytic {S : Mat d} (h : IsUnit (S+1).det) :
    AnalyticAt ℝ (@cayleyChart d) S := by
  have hi : AnalyticAt ℝ (fun A : Mat d => A+1) S := analyticAt_id.add analyticAt_const
  have hn : AnalyticAt ℝ (fun A : Mat d => (-paperJ d) * (A-1)) S :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  exact hn.mul (analytic_inv_matrix hi h)

theorem spCoordinates_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {F : E → SpGroup d}
    (ha : AnalyticAt ℝ (fun u => (F u).val) x) (h : IsUnit ((F x).val+1).det) :
    AnalyticAt ℝ (fun u => spCoordinates (F u)) x :=
  ((spProjection d).analyticAt _).comp ((spCayleyChart_analytic h).comp
    (f := fun u => (F u).val) (x := x) ha)

/-- The forward and inverse formulas are total. Only their indicated
open source and target enter the inverse and continuity laws. -/
def spCayleyHomeomorph (d : ℕ) : OpenPartialHomeomorph (SpGroup d) (spSymmetricSpace d) where
  toFun := spCoordinates
  invFun := fun L => spImage (cayley L.val)
  source := {S | IsUnit (S.val+1).det}
  target := {L | IsUnit (1-paperJ d*L.val).det}
  map_source' := by
    intro S hS
    change IsUnit (1-paperJ d*(spCoordinates S).val).det
    rw [spCoordinates_val hS]
    exact cayleyChart_regular hS
  map_target' := by
    intro L hL
    change IsUnit ((spImage (cayley L.val)).val+1).det
    rw [spImage_val (cayley_symplectic L.property hL)]
    exact cayley_plus_unit hL
  left_inv' := by
    intro S hS
    apply Subtype.ext
    rw [spCoordinates_val hS,cayleyChart_right hS,spImage_val S.property]
  right_inv' := by
    intro L hL
    have he := spImage_val (cayley_symplectic (L := L.val) L.property hL)
    have hu : IsUnit ((spImage (cayley L.val)).val+1).det := by
      rw [he]
      exact cayley_plus_unit hL
    apply Subtype.ext
    rw [spCoordinates_val hu,he,cayleyChart_left hL (cayley_plus_unit hL)]
  continuousOn_toFun := by
    intro S hS
    exact ((spProjection d).continuous.continuousAt.comp
      ((spCayleyChart_analytic hS).continuousAt.comp
        (f := fun S : SpGroup d => S.val) (x := S) continuous_subtypeVal.continuousAt)).continuousWithinAt
  continuousOn_invFun := by
    apply spImage_continuousOn
    · intro L hL
      exact ((spCayley_analytic hL).continuousAt.comp (x := L)
        (f := fun L : spSymmetricSpace d => L.val) continuous_subtypeVal.continuousAt).continuousWithinAt
    · exact fun L hL => cayley_symplectic L.property hL
  open_source := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne_fun (by fun_prop) continuous_const
  open_target := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne_fun (by fun_prop) continuous_const

theorem spChart_one_mem (d : ℕ) : (1 : SpGroup d) ∈ (spCayleyHomeomorph d).source := by
  change IsUnit ((1 : Mat d)+1).det
  have hu : IsUnit ((1:ℝ)+1) := isUnit_iff_ne_zero.mpr (by norm_num)
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  simpa using hu.map (algebraMap ℝ (Mat d))

theorem spChart_symm_zero (d : ℕ) :
    (spCayleyHomeomorph d).symm 0 = 1 := by
  have h := (spCayleyHomeomorph d).left_inv (spChart_one_mem d)
  change (spCayleyHomeomorph d).symm (spCoordinates 1) = 1 at h
  rwa [spCoordinates_one] at h

theorem spChart_symm_analytic (d : ℕ) :
    AnalyticAt ℝ (fun L : spSymmetricSpace d => ((spCayleyHomeomorph d).symm L).val) 0 := by
  let e := spCayleyHomeomorph d
  have hz : (0 : spSymmetricSpace d) ∈ e.target := by
    change IsUnit (1 - paperJ d * (0 : Mat d)).det
    simp
  have h : AnalyticAt ℝ (fun L : spSymmetricSpace d => cayley L.val) 0 :=
    (spCayley_analytic (L := (0 : spSymmetricSpace d).val) hz).comp
      (f := (spSymmetricSpace d).subtypeL) (x := 0)
      ((spSymmetricSpace d).subtypeL.analyticAt _)
  apply h.congr
  filter_upwards [e.open_target.mem_nhds hz] with L hL
  exact (spImage_val (cayley_symplectic (L := L.val) L.property hL)).symm

/-- Analyticity of the symplectic group law and inverse in the actual
symmetric Cayley coordinates. -/
def spAnalyticChart (d : ℕ) :
    PaperLocalAnalyticGroupChartDot (SpGroup d) (spSymmetricSpace d) where
  chart := spCayleyHomeomorph d
  one_mem := spChart_one_mem d
  chart_one := spCoordinates_one d
  mul_analytic := by
    let e := spCayleyHomeomorph d
    let F := fun p : spSymmetricSpace d × spSymmetricSpace d => e.symm p.1 * e.symm p.2
    refine spCoordinates_analytic (F := F) ?_ ?_
    · have h := spChart_symm_analytic d
      exact (h.comp (f := Prod.fst) (x := (0 : spSymmetricSpace d × spSymmetricSpace d))
        analyticAt_fst).mul (h.comp (f := Prod.snd) (x := (0 : spSymmetricSpace d × spSymmetricSpace d))
          analyticAt_snd)
    · have hz : F 0 = 1 := by simp [F,e,spChart_symm_zero]
      rw [hz]
      exact spChart_one_mem d
  inv_analytic := by
    let e := spCayleyHomeomorph d
    let F := fun L : spSymmetricSpace d => (e.symm L)⁻¹
    refine spCoordinates_analytic (F := F) ?_ ?_
    · have hT : AnalyticAt ℝ (fun L : spSymmetricSpace d => (e.symm L).valᵀ) 0 :=
        ((matTranspose d).analyticAt _).comp (spChart_symm_analytic d)
      change AnalyticAt ℝ (fun L : spSymmetricSpace d =>
        -J (Fin d) ℝ * (e.symm L).valᵀ * J (Fin d) ℝ) 0
      exact (analyticAt_const.mul hT).mul analyticAt_const
    · have hz : F 0 = 1 := by simp [F,e,spChart_symm_zero]
      rw [hz]
      exact spChart_one_mem d

#print axioms spCayleyHomeomorph
#print axioms spAnalyticChart
end Flandrin.Graph
