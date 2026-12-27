module
public import HermiteActual
public import Ellipsoid

@[expose] public section
namespace Flandrin
open Set MeasureTheory Complex ContinuousLinearMap Filter
open scoped Topology ComplexInnerProductSpace
noncomputable section
/-- The exact Hermites, not just an ambient Fock compression, supply every
coordinate. Completeness gives surjectivity of the actual Bargmann isometry. -/
theorem physicalBargmann_surjective (d:ℕ):Function.Surjective (bargmann d):=by
 classical
 intro v
 change v∈range (bargmann d)
 have hclosed:IsClosed (range (bargmann d)):=(bargmann d).isometry.isClosedEmbedding.isClosed_range
 have H:HasSum (fun k=>lp.single 2 k (v k)) v:=lp.hasSum_single ENNReal.ofNat_ne_top v
 apply hclosed.mem_of_tendsto H (Eventually.of_forall ?_)
 intro I
 refine ⟨∑k∈I,v k • physicalHermite k,?_⟩
 rw [map_sum]
 apply Finset.sum_congr rfl;intro k _
 rw [map_smul,bargmann_hermite,←lp.single_smul]
 simp
theorem bargmann_adjoint_right (d:ℕ)(v:CoeffH (Fin d→ℕ)):
 bargmann d (adjoint (bargmann d).toContinuousLinearMap v)=v:=by
 obtain ⟨f,rfl⟩:=physicalBargmann_surjective d v
 have H:=(norm_map_iff_adjoint_comp_self (bargmann d).toContinuousLinearMap).mp (bargmann d).norm_map
 have ht:=congrArg (fun L:PhysicalH d→L[ℂ]PhysicalH d=>L f) H
 change adjoint (bargmann d).toContinuousLinearMap ((bargmann d) f)=f at ht
 rw [ht]
theorem physical_ellipsoid_coord {d:ℕ}(a:Fin (d+1)→ℝ)(ha:∀i,0<a i)(R:ℝ)(hR:0<R)(f:PhysicalH (d+1))(i:Fin (d+1)→ℕ):
 bargmann (d+1) (ellipsoidDiag a ha R hR f) i=(modeCDF i a R:ℂ)*bargmann (d+1) f i:=by
 have hB:∀k,|modesAt a R k|≤vacuumMass a R:=fun k=>mode_vacuum_dominates k a ha R hR
 let v:=diagOperator (modesAt a R) (vacuumMass a R) (vacuum_nonneg a ha R hR) hB (bargmann (d+1) f)
 change bargmann (d+1) (adjoint (bargmann (d+1)).toContinuousLinearMap v) i=_
 rw [bargmann_adjoint_right]
 rfl
/-- Exact pairwise operator commutation for every common-system pair of
positive diagonal ellipsoids. This is not multiplicativity on intersections. -/
theorem physical_ellipsoid_diagonal_commute {d:ℕ}(a b:Fin (d+1)→ℝ)
 (ha:∀i,0<a i)(hb:∀i,0<b i)(R S:ℝ)(hR:0<R)(hS:0<S):
 (ellipsoidDiag a ha R hR).comp (ellipsoidDiag b hb S hS)=
 (ellipsoidDiag b hb S hS).comp (ellipsoidDiag a ha R hR):=by
 ext1 f
 change ellipsoidDiag a ha R hR (ellipsoidDiag b hb S hS f)=ellipsoidDiag b hb S hS (ellipsoidDiag a ha R hR f)
 apply (bargmann (d+1)).injective
 ext i
 simp only [physical_ellipsoid_coord]
 ring
#print axioms physicalBargmann_surjective
#print axioms physical_ellipsoid_diagonal_commute
end
end Flandrin