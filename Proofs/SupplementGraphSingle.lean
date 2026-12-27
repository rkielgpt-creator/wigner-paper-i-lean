module
public import SupplementGraphVelocity
public import SupplementGraphSymmetric

@[expose] public section

/-! # The exact strong logarithmic derivative on the common physical domain

The differentiated normalizing amplitude and the constant term of
the differentiated quadratic symbol are real. Unitarity and symmetry
force their sum to vanish on every regular interval.
-/

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate Matrix

variable {d : ℕ} {P Q : Mat d} {x y : ℝ}

theorem no_drift {U : ℝ → Lift d} {v w : PhysicalH d} (hv : v ≠ 0) (hw : ⟪v,w⟫ = ⟪w,v⟫)
    {r : ℝ} (h : HasDerivAt (fun t => U t v) (I • U x w + (r:ℂ) • U x v) x) :
    r = 0 := by
  have he := h.inner ℂ h
  simp only [inner_add_right,inner_smul_right,inner_add_left,inner_smul_left,conj_I,conj_ofReal,
    LinearIsometryEquiv.inner_map_map,hw] at he
  have hh := he.unique (hasDerivAt_const x _)
  have hp : (2:ℂ) * (r:ℂ) * ⟪v,v⟫ = 0 := by linear_combination hh
  have hn : ⟪v,v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  exact ofReal_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)).resolve_left
    (by norm_num))

theorem correction_zero (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm)
    (h : good P Q y x) : correction P Q y x = 0 := by
  have hh := single_with_drift hd hp hq h (xPacket 0)
  apply no_drift _ _ hh
  · rw [embed_packet]; exact vacuum_ne _
  · exact symmetric_symbol hd (body_symm hp _) _ _

theorem single_body (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    BodyAt hd (single P Q y) (coeffC P Q x y) (coeffG P Q x y) x := by
  refine ⟨single_strong hp hq h,cayley_symplectic (mix_symm hp hq _ _) h,
    (single_calibrated hp hq h).cov,body_symm hp _,?_⟩
  intro v
  have hh := single_with_drift hd hp hq h v
  rw [correction_zero hd hp hq h,ofReal_zero,zero_smul,add_zero] at hh
  exact hh

#print axioms single_body
end Flandrin.Graph
