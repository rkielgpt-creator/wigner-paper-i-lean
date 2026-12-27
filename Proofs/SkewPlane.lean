module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Module
open scoped RealInnerProductSpace
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- One invariant Euclidean two-plane for an invertible real skew endomorphism. -/
theorem skew_plane (A:E→ₗ[ℝ]E) (h:∀u v,⟪A u,v⟫= -⟪u,A v⟫) (hi:Function.Injective A)
    (hd:0<finrank ℝ E) :
    ∃ (q p:E) (r:ℝ),0<r ∧ ‖q‖=1 ∧ ‖p‖=1 ∧ ⟪q,p⟫=0 ∧ A q=r•p ∧ A p=(-r)•q := by
  let T:=A.comp A
  have ht : T.IsSymmetric := by
    intro u v
    change ⟪A (A u),v⟫=⟪u,A (A v)⟫
    rw [h (A u) v,h u (A v),neg_neg]
  let i:Fin (finrank ℝ E) := ⟨0,hd⟩
  let q:=(ht.eigenvectorBasis rfl) i
  let y:=A q
  let s:=ht.eigenvalues rfl i
  have hq : ‖q‖=1 := (ht.eigenvectorBasis rfl).orthonormal.1 i
  have hy : y≠0 := by
    intro hz
    have he : A q=A 0 := by simpa [y] using hz
    have := hi he; rw [this,norm_zero] at hq; norm_num at hq
  have hr : 0<‖y‖ := norm_pos_iff.mpr hy
  have he : A y=s•q := ht.apply_eigenvectorBasis rfl i
  have hs : s= -(‖y‖^2) := by
    have he' := h y q
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hq] at he'
    change _= -⟪y,y⟫ at he'
    simpa [real_inner_self_eq_norm_sq] using he'
  have hxy : ⟪q,y⟫=0 := by
    have hv:=h q q; change ⟪y,q⟫= -⟪q,y⟫ at hv; rw [real_inner_comm q y] at hv; linarith
  refine ⟨q,‖y‖⁻¹•y,‖y‖,hr,hq,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  · rw [real_inner_smul_right,hxy,mul_zero]
  · rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · rw [map_smul,he,smul_smul,hs]; congr 1; field_simp <;> ring
#print axioms skew_plane
end
end Flandrin
