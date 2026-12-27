module
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
/-- Actual finite list of identity loops in the original literal
sample column order, not a different group word. -/
def oneParamIntrinsicLoopProductDot {G J : Type*} [Group G] (w : List J)
    (a : J→ℝ→G) (z : J→ℝ) : G :=
  w.foldr (fun k p=>a k (z k)*p) 1

theorem oneParamIntrinsicLoopProduct_zero_dot {G J : Type*} [Group G] (w : List J)
    (a : J→ℝ→G) (ha : ∀ k,a k 0=1) :
    oneParamIntrinsicLoopProductDot w a 0=1 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    change a k 0*oneParamIntrinsicLoopProductDot w a 0=1
    rw [ha,ih,one_mul]

theorem oneParamIntrinsicLoopProduct_axis_notmem_dot {G J : Type*} [Group G] [DecidableEq J]
    (w : List J) (a : J→ℝ→G) (ha : ∀ k,a k 0=1) (j : J) (t : ℝ) (hj : j∉w) :
    oneParamIntrinsicLoopProductDot w a (t • (Pi.single j (1:ℝ) : J→ℝ))=1 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hjk : j≠k := fun h=>hj (List.mem_cons.mpr (Or.inl h))
    have hjw : j∉w := fun h=>hj (List.mem_cons_of_mem _ h)
    have hne : k≠j := Ne.symm hjk
    change a k ((t • (Pi.single j (1:ℝ) : J→ℝ)) k)*
      oneParamIntrinsicLoopProductDot w a (t • Pi.single j (1:ℝ))=1
    simp only [Pi.smul_apply,Pi.single_eq_of_ne hne,smul_zero,ha,ih hjw,one_mul]

theorem oneParamIntrinsicLoopProduct_axis_dot {G J : Type*} [Group G] [DecidableEq J]
    (w : List J) (a : J→ℝ→G) (ha : ∀ k,a k 0=1) (j : J) (t : ℝ)
    (hn : w.Nodup) (hj : j∈w) :
    oneParamIntrinsicLoopProductDot w a (t • (Pi.single j (1:ℝ) : J→ℝ))=a j t := by
  induction w with
  | nil => simp at hj
  | cons k w ih =>
    obtain ⟨hkn,hn'⟩ := List.nodup_cons.mp hn
    by_cases hkj : k=j
    · subst k
      change a j ((t • (Pi.single j (1:ℝ) : J→ℝ)) j)*
        oneParamIntrinsicLoopProductDot w a (t • Pi.single j (1:ℝ))=a j t
      rw [oneParamIntrinsicLoopProduct_axis_notmem_dot w a ha j t hkn]
      simp
    · have hj' : j∈w := (List.mem_cons.mp hj).resolve_left (Ne.symm hkj)
      change a k ((t • (Pi.single j (1:ℝ) : J→ℝ)) k)*
        oneParamIntrinsicLoopProductDot w a (t • Pi.single j (1:ℝ))=a j t
      simp only [Pi.smul_apply,Pi.single_eq_of_ne hkj,smul_zero,ha,ih hn' hj',one_mul]

#print axioms oneParamIntrinsicLoopProduct_zero_dot
#print axioms oneParamIntrinsicLoopProduct_axis_notmem_dot
#print axioms oneParamIntrinsicLoopProduct_axis_dot

end Wigner.Supplement51.Parametric
