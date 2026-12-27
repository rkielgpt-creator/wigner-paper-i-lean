module
public import WignerSupplementActualSymmetricReserveFineSpeedDot

@[expose] public section

/-! Literal physical reserve ratio in an enlarged coarse
normalization frame. A fixed small τ is chosen first, then
the physical initial scale is restricted by r₀≤τρ, so frame
scales are δ_c/τ and η_c/τ (not the original physical scales).
Physical word parameters in [-3,3] are evaluated at the
actual normalized argument τu. Fine/coarse ratios are
unchanged, and the actual reserved derivative carries τt
times the fine/coarse ratio. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperEnlargedFrame_physical_scale_dot (τ ρ r₀ δc ηc : ℝ)
    (hτ : 0<τ) (h₀ : r₀≤τ*ρ) (hδ : 0<δc) (hη : 0<ηc)
    (hδ₀ : δc≤r₀) (hη₀ : ηc≤r₀) :
    0<δc/τ ∧ δc/τ≤ρ ∧ 0<ηc/τ ∧ ηc/τ≤ρ ∧
    (∀ u : ℝ,(δc/τ)*(τ*u)=δc*u ∧ (ηc/τ)*(τ*u)=ηc*u) := by
  refine ⟨div_pos hδ hτ,(div_le_iff₀ hτ).mpr (hδ₀.trans (by simpa [mul_comm] using h₀)),
    div_pos hη hτ,(div_le_iff₀ hτ).mpr (hη₀.trans (by simpa [mul_comm] using h₀)),?_⟩
  intro u
  constructor <;> field_simp [hτ.ne']

theorem paperEnlargedFrame_fine_argument_dot (τ δc δf u : ℝ)
    (hτ : 0<τ) (hδc : 0<δc) :
    (δc/τ)*(τ*(δf/δc)*u)=δf*u := by
  field_simp [hτ.ne',hδc.ne']

theorem paperEnlargedFrame_whole_cube_argument_dot (τ R u : ℝ)
    (hτ : 0<τ) (hR : 3*τ<R) (hu : |u|≤3) : |τ*u|<R := by
  rw [abs_mul,abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left hu hτ.le).trans_lt (by simpa [mul_comm] using hR)

theorem paperEnlargedFrame_fine_path_argument_dot (τ R «λ» u s : ℝ)
    (hτ : 0<τ) (hR : 2*τ<R) («hλ» : 0≤«λ» ∧ «λ»≤1) (hu : |u|≤2) (hs : |s|≤1) :
    τ*«λ»*u*s∈Ioo (-R) R := by
  apply abs_lt.mp
  simp only [abs_mul,abs_of_pos hτ,abs_of_nonneg «hλ».1]
  calc
    _ ≤ τ*1*2*1 := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left «hλ».2 hτ.le) hu (abs_nonneg _) (by positivity))
      hs (abs_nonneg _) (by positivity)
    _ = 2*τ := by ring
    _ < R := hR

/-- Actual physical signed reserve atom, varying one axis
from zero to its true fine parameter s*t. Axis true is the
second argument y, axis false is the first argument x.
The other actual fine-scaled argument remains frozen. -/
def paperPhysicalSymmetricReserveAtomDot {d : ℕ} (X Y : ℝ→Mat d)
    (δf ηf z t : ℝ) (axis sign : Bool) : ℝ→Mat d :=
  if axis then paperSignedSymmetricAffineAtomDot X Y sign (δf*z) 0 0 (ηf*t)
  else paperSignedSymmetricAffineAtomDot X Y sign 0 (δf*t) (ηf*z) 0

/-- Exact reexpression of the actual physical fine atom in
the enlarged coarse half curves. No different group element,
and no replacement of actual fine scale by a gap index. -/
theorem paperPhysicalSymmetricReserveAtom_reexpress_dot {d : ℕ} (X Y : ℝ→Mat d)
    (τ δc ηc δf ηf z t : ℝ) (axis sign : Bool)
    (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc) :
    paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign =
      paperSignedSymmetricAffineAtomDot (fun u=>X ((δc/τ)*u)) (fun u=>Y ((ηc/τ)*u)) sign
        (if axis then τ*(δf/δc)*z else 0) (if axis then 0 else τ*(δf/δc)*t)
        (if axis then 0 else τ*(ηf/ηc)*z) (if axis then τ*(ηf/ηc)*t else 0) := by
  funext s
  have hx (u : ℝ) : (δc/τ)*(τ*(δf/δc)*u)=δf*u :=
    paperEnlargedFrame_fine_argument_dot τ δc δf u hτ hδc
  have hy (u : ℝ) : (ηc/τ)*(τ*(ηf/ηc)*u)=ηf*u :=
    paperEnlargedFrame_fine_argument_dot τ ηc ηf u hτ hηc
  have hxVar : (δc/τ)*(τ*(δf/δc)*t*s)=(δf*t)*s := by
    calc
      _ = (δc/τ)*(τ*(δf/δc)*(t*s)) := by ring
      _ = δf*(t*s) := hx _
      _ = _ := by ring
  have hyVar : (ηc/τ)*(τ*(ηf/ηc)*t*s)=(ηf*t)*s := by
    calc
      _ = (ηc/τ)*(τ*(ηf/ηc)*(t*s)) := by ring
      _ = ηf*(t*s) := hy _
      _ = _ := by ring
  cases axis <;> cases sign <;>
    simp only [paperPhysicalSymmetricReserveAtomDot,paperSignedSymmetricAffineAtomDot,
      Bool.false_eq_true,ite_false,ite_true,zero_mul,add_zero,zero_add,hxVar,hyVar,hx,hy]

/-- Exact normalized fine speed of the literal physical
reserve atom, both signs and both designated axes, in the
fixed enlarged coarse frame. The actual dyadic ratio itself
is not assumed equal to a gap-index until the separate exact
scale-ratio identity is applied. -/
theorem paperActualPhysicalReserveAtom_speed_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ w : G,q (w:Mat d)=w) (X Y : ℝ→Mat d)
    (τ δc ηc δf ηf z t s R M : ℝ) (axis sign : Bool)
    (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc)
    (hδf : 0<δf ∧ δf≤δc) (hηf : 0<ηf ∧ ηf≤ηc)
    (hR : 2*τ<R) (hM : 1≤M) (hz : |z|≤2) (ht : |t|≤2) (hs : |s|≤1)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (fun i=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u))) (Ioo (-R) R) M) :
    let A := paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign
    DifferentiableAt ℝ A s ∧ IsUnit (A s) ∧ paperMatrixLeftBodyDot A s∈G ∧
    (∀ w∈G,paperMatrixAdjointDot A s w∈G) ∧
    ‖paperActualBasisAdjointDot G b q A s‖≤M^3 ∧
    ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot A s)‖≤
      4*τ*M^4*(if axis then ηf/ηc else δf/δc) := by
  have hδ : 0≤δf/δc ∧ δf/δc≤1 := ⟨(div_pos hδf.1 hδc).le,(div_le_one hδc).mpr hδf.2⟩
  have hδpos := hδf.1
  have hηpos := hηf.1
  have hη : 0≤ηf/ηc ∧ ηf/ηc≤1 := ⟨(div_pos hηf.1 hηc).le,(div_le_one hηc).mpr hηf.2⟩
  have hx₁ := paperEnlargedFrame_fine_path_argument_dot τ R (δf/δc) t s hτ hR hδ ht hs
  have hy₁ := paperEnlargedFrame_fine_path_argument_dot τ R (ηf/ηc) t s hτ hR hη ht hs
  have hx₀ : τ*(δf/δc)*z∈Ioo (-R) R := by
    simpa only [mul_one] using paperEnlargedFrame_fine_path_argument_dot τ R (δf/δc) z 1 hτ hR hδ hz (by simp)
  have hy₀ : τ*(ηf/ηc)*z∈Ioo (-R) R := by
    simpa only [mul_one] using paperEnlargedFrame_fine_path_argument_dot τ R (ηf/ηc) z 1 hτ hR hη hz (by simp)
  let cx := if axis then τ*(δf/δc)*z else 0
  let «λx» := if axis then 0 else τ*(δf/δc)*t
  let cy := if axis then 0 else τ*(ηf/ηc)*z
  let «λy» := if axis then τ*(ηf/ηc)*t else 0
  have hx : cx+«λx»*s∈Ioo (-R) R := by
    cases axis <;> simp [cx,«λx»] <;> assumption
  have hy : cy+«λy»*s∈Ioo (-R) R := by
    cases axis <;> simp [cy,«λy»] <;> assumption
  have hAtom := paperActualSignedSymmetricAffineAtom_speed_dot G (fun _ : Bool=>b) q hq
    (fun i=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u)))
    (Ioo (-R) R) M hM hData true false rfl sign cx «λx» cy «λy» s hx hy
  dsimp only at hAtom
  have he : paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign =
      paperSignedSymmetricAffineAtomDot
        ((fun i : Bool=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u))) true)
        ((fun i : Bool=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u))) false)
        sign cx «λx» cy «λy» :=
    paperPhysicalSymmetricReserveAtom_reexpress_dot X Y τ δc ηc δf ηf z t axis sign hτ hδc hηc
  dsimp only
  rw [he]
  refine ⟨hAtom.1,hAtom.2.1,hAtom.2.2.1,hAtom.2.2.2.1,hAtom.2.2.2.2.1,?_⟩
  refine hAtom.2.2.2.2.2.trans ?_
  cases axis
  · simp only [«λx»,«λy»,Bool.false_eq_true,ite_false,abs_zero,mul_zero,add_zero,abs_mul,
      abs_of_pos hτ,abs_of_nonneg hδ.1]
    calc
      _ ≤ M^4*(τ*(δf/δc)*2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ ≤ 4*τ*M^4*(δf/δc) := by nlinarith only [show 0≤τ*M^4*(δf/δc) by positivity]
  · simp only [«λx»,«λy»,ite_true,abs_zero,zero_add,abs_mul,abs_of_pos hτ,abs_of_nonneg hη.1]
    calc
      _ ≤ M^4*(2*(τ*(ηf/ηc)*2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num))
        (by positivity)
      _ = _ := by ring

/-- Actual reserve shift speed in physical indices. The
final explicit ratio identity can be supplied by the true
dyadic absolute-coordinate scale theorem. -/
theorem paperActualPhysicalReserveShift_speed_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ w : G,q (w:Mat d)=w) (X Y : ℝ→Mat d) (B : Mat d)
    (τ δc ηc δf ηf z t s R M H : ℝ) (axis sign : Bool) (k : ℕ)
    (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc)
    (hδf : 0<δf ∧ δf≤δc) (hηf : 0<ηf ∧ ηf≤ηc)
    (hR : 2*τ<R) (hM : 1≤M) (hz : |z|≤2) (ht : |t|≤2) (hs : |s|≤1)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (fun i=>if i then (fun u=>X ((δc/τ)*u)) else (fun u=>Y ((ηc/τ)*u))) (Ioo (-R) R) M)
    (hB : IsUnit B) (hPresB : ∀ w∈G,B⁻¹*w*B∈G)
    (hAdjB : ‖paperActualBasisAdjointDot G b q (fun _ : ℝ=>B) s‖≤H)
    (hRatio : (if axis then ηf/ηc else δf/δc)=(1/2:ℝ)^k) :
    let A := paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign
    let h := fun u=>B⁻¹*(A 0)⁻¹*A u*B
    h 0=1 ∧ DifferentiableAt ℝ h s ∧ IsUnit (h s) ∧ paperMatrixLeftBodyDot h s∈G ∧
      ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h s)‖≤
        (H*(4*τ*M^4))*(1/2:ℝ)^k := by
  let A := paperPhysicalSymmetricReserveAtomDot X Y δf ηf z t axis sign
  have hAt := paperActualPhysicalReserveAtom_speed_dot G b q hq X Y τ δc ηc δf ηf z t s R M axis sign
    hτ hδc hηc hδf hηf hR hM hz ht hs hData
  have hA₀ := paperActualPhysicalReserveAtom_speed_dot G b q hq X Y τ δc ηc δf ηf z t 0 R M axis sign
    hτ hδc hηc hδf hηf hR hM hz ht (by simp) hData
  have hh := paperActualReserveShift_leftSpeed_dot G b q hq A B s
    (4*τ*M^4*(if axis then ηf/ηc else δf/δc)) H
    hA₀.2.1 hB hAt.2.1 hAt.1 hAt.2.2.1 hPresB hAt.2.2.2.2.2 hAdjB
  simpa only [hRatio,mul_assoc] using hh

#print axioms paperEnlargedFrame_physical_scale_dot
#print axioms paperEnlargedFrame_fine_argument_dot
#print axioms paperEnlargedFrame_whole_cube_argument_dot
#print axioms paperEnlargedFrame_fine_path_argument_dot
#print axioms paperPhysicalSymmetricReserveAtom_reexpress_dot
#print axioms paperActualPhysicalReserveAtom_speed_dot
#print axioms paperActualPhysicalReserveShift_speed_dot
end Flandrin.Graph
