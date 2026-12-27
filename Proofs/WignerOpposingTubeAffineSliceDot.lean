module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Norm-one affine restrictions of actual finite jets

A joint smooth chart may be restricted to any affine isometric slice
without derivative loss. All derivatives are ordinary derivatives at
the actual evaluation point. The argument uses only a finite-order
open neighborhood, not a global smooth extension or a change of the
operator under study. The explicit finite append embedding realizes
the fixed six/ free four chart of the high angular amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set
open scoped ContDiff Topology

section Affine
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affineSlice_contDiffAt_dot (a : F) (L : E→ₗᵢ[ℝ]F)
    {f : F→G} {x : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (a+L x)) :
    ContDiffAt ℝ n (fun y : E=>f (a+L y)) x :=
  hf.comp x (contDiffAt_const.add L.toContinuousLinearMap.contDiff.contDiffAt)

/-- Exact multilinear derivative of an affine isometric restriction,
locally at the actual joint point, for every finite order. -/
theorem affineSlice_iteratedFDeriv_eq_dot (a : F) (L : E→ₗᵢ[ℝ]F)
    {f : F→G} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f (a+L x)) :
    iteratedFDeriv ℝ n (fun y : E=>f (a+L y)) x=
      (iteratedFDeriv ℝ n f (a+L x)).compContinuousLinearMap
        (fun _=>L.toContinuousLinearMap) := by
  let C:=L.toContinuousLinearMap
  let g:=fun y : F=>f (a+y)
  have hgAt : ContDiffAt ℝ n g (C x) :=
    hf.comp (C x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,hU,hx,hgU⟩ := hgAt.contDiffOn' le_rfl (by simp)
  have hg : ContDiffOn ℝ n g U := by simpa using hgU
  have hpre : IsOpen (C ⁻¹' U) := hU.preimage C.continuous
  have hzAt : ContDiffAt ℝ n (g ∘ C) x := hgAt.comp x C.contDiff.contDiffAt
  have hh : iteratedFDerivWithin ℝ n (g ∘ C) (C ⁻¹' U) x=
      (iteratedFDerivWithin ℝ n g U (C x)).compContinuousLinearMap
        (fun _=>C) :=
    C.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hpre.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hzAt hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hgAt hx] at hh
  have hshift : iteratedFDeriv ℝ n g (C x)=iteratedFDeriv ℝ n f (a+L x) := by
    change iteratedFDeriv ℝ n (fun y : F=>f (a+y)) (C x)=_
    exact iteratedFDeriv_comp_add_left n a (C x)
  change iteratedFDeriv ℝ n (g ∘ C) x=
    (iteratedFDeriv ℝ n f (a+L x)).compContinuousLinearMap (fun _=>C)
  rw [hh,hshift]

theorem affineSlice_norm_iteratedFDeriv_le_dot (a : F) (L : E→ₗᵢ[ℝ]F)
    {f : F→G} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f (a+L x)) :
    ‖iteratedFDeriv ℝ n (fun y : E=>f (a+L y)) x‖≤
      ‖iteratedFDeriv ℝ n f (a+L x)‖ := by
  rw [affineSlice_iteratedFDeriv_eq_dot a L hf]
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le
    (iteratedFDeriv ℝ n f (a+L x)) (fun _=>L)

theorem affineSlice_allJets_le_dot (a : F) (L : E→ₗᵢ[ℝ]F)
    {f : F→G} {x : E} (hf : ContDiffAt ℝ ∞ f (a+L x)) :
    ContDiffAt ℝ ∞ (fun y : E=>f (a+L y)) x ∧
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun y : E=>f (a+L y)) x‖≤
        ‖iteratedFDeriv ℝ n f (a+L x)‖ :=
  ⟨affineSlice_contDiffAt_dot a L hf,
    fun _=>affineSlice_norm_iteratedFDeriv_le_dot a L (hf.of_le (by simp))⟩

end Affine

section FiniteAppend

/-- Isometric zero-prefix insertion for the ordinary finite Pi
sup norm. This uses no Euclidean-norm identification. -/
def affineFinAppendZeroIsoDot (m n : ℕ) :
    (Fin n→ℝ)→ₗᵢ[ℝ](Fin (m+n)→ℝ) where
  toLinearMap :=
    {toFun := fun x=>Fin.append (0 : Fin m→ℝ) x
     map_add' := by
       intro x y
       funext i
       refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
         simp [Pi.add_apply]
     map_smul' := by
       intro c x
       funext i
       refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
         simp [Pi.smul_apply]}
  norm_map' := by
    intro x
    change ‖Fin.append (0 : Fin m→ℝ) x‖=‖x‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simp
      · simpa only [Fin.append_right] using norm_le_pi_norm x j
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (Fin.append (0 : Fin m→ℝ) x))).mpr
      intro j
      simpa only [Fin.append_right] using
        norm_le_pi_norm (Fin.append (0 : Fin m→ℝ) x) (Fin.natAdd m j)

theorem affineFinAppendZeroIso_apply_dot (m n : ℕ) (x : Fin n→ℝ) :
    affineFinAppendZeroIsoDot m n x=Fin.append (0 : Fin m→ℝ) x := rfl

/-- The affine chart attachment is exactly the finite append with
the fixed prefix; it is not a rescaled or approximating chart. -/
theorem affineFinAppend_attach_dot {m n : ℕ} (s : Fin m→ℝ) (x : Fin n→ℝ) :
    Fin.append s (0 : Fin n→ℝ)+affineFinAppendZeroIsoDot m n x=Fin.append s x := by
  rw [affineFinAppendZeroIso_apply_dot]
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp [Pi.add_apply]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affineFinAppend_norm_iteratedFDeriv_le_dot {m n k : ℕ}
    (s : Fin m→ℝ) {f : (Fin (m+n)→ℝ)→G} {x : Fin n→ℝ}
    (hf : ContDiffAt ℝ k f (Fin.append s x)) :
    ‖iteratedFDeriv ℝ k (fun y : Fin n→ℝ=>f (Fin.append s y)) x‖≤
      ‖iteratedFDeriv ℝ k f (Fin.append s x)‖ := by
  have hf' : ContDiffAt ℝ k f
      (Fin.append s (0 : Fin n→ℝ)+affineFinAppendZeroIsoDot m n x) := by
    rwa [affineFinAppend_attach_dot]
  simpa only [affineFinAppend_attach_dot] using
    affineSlice_norm_iteratedFDeriv_le_dot (Fin.append s (0 : Fin n→ℝ))
      (affineFinAppendZeroIsoDot m n) hf'

theorem affineFinAppend_allJets_le_dot {m n : ℕ}
    (s : Fin m→ℝ) {f : (Fin (m+n)→ℝ)→G} {x : Fin n→ℝ}
    (hf : ContDiffAt ℝ ∞ f (Fin.append s x)) :
    ContDiffAt ℝ ∞ (fun y : Fin n→ℝ=>f (Fin.append s y)) x ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun y : Fin n→ℝ=>f (Fin.append s y)) x‖≤
        ‖iteratedFDeriv ℝ k f (Fin.append s x)‖ := by
  have hf' : ContDiffAt ℝ ∞ f
      (Fin.append s (0 : Fin n→ℝ)+affineFinAppendZeroIsoDot m n x) := by
    rwa [affineFinAppend_attach_dot]
  simpa only [affineFinAppend_attach_dot] using
    affineSlice_allJets_le_dot (Fin.append s (0 : Fin n→ℝ))
      (affineFinAppendZeroIsoDot m n) hf'

/-- High-band attachment: six fixed coordinates
(σ/q, σq, 1/q, σ/η, η, g), four free coordinates (z,U,V,θ).
The complex-valued physical amplitude loses no derivative factor. -/
theorem highFin10_affine_slice_allJets_dot
    (s : Fin 6→ℝ) {f : (Fin 10→ℝ)→ℂ} {x : Fin 4→ℝ}
    (hf : ContDiffAt ℝ ∞ f (Fin.append s x)) :
    ContDiffAt ℝ ∞ (fun y : Fin 4→ℝ=>f (Fin.append s y)) x ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun y : Fin 4→ℝ=>f (Fin.append s y)) x‖≤
        ‖iteratedFDeriv ℝ k f (Fin.append s x)‖ :=
  affineFinAppend_allJets_le_dot s hf

end FiniteAppend

#print axioms affineSlice_contDiffAt_dot
#print axioms affineSlice_iteratedFDeriv_eq_dot
#print axioms affineSlice_norm_iteratedFDeriv_le_dot
#print axioms affineSlice_allJets_le_dot
#print axioms affineFinAppendZeroIso_apply_dot
#print axioms affineFinAppend_attach_dot
#print axioms affineFinAppend_norm_iteratedFDeriv_le_dot
#print axioms affineFinAppend_allJets_le_dot
#print axioms highFin10_affine_slice_allJets_dot

end Wigner.Opposing.Tube
end
