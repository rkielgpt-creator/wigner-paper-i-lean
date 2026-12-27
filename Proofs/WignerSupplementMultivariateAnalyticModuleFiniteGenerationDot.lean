module
public import WignerSupplementMultivariateConvergentAnalyticGeneratedModuleDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators Classical

local instance : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩

theorem paperMultiConvergentModule_normalized_mem_dot {n m : ℕ}
    {M : Set (PaperMultiTermDot n m→ℝ)} (hM : PaperMultiConvergentModuleDot M)
    (f : PaperMultiTermDot n m→ℝ) (hf : f∈M) (l : PaperMultiTermDot n m) :
    (fun k => f k/f l)∈M := by
  have h := hM.cauchy_mem (paperMultiScalarConstDot n (f l)⁻¹)
    (paperMultiScalarConst_convergent_dot n (f l)⁻¹) f hf
  rw [paperMultiCauchy_const_left_dot] at h
  have he : (f l)⁻¹ • f = fun k => f k/f l := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  exact he ▸ h

/-- A complementary remainder of a true convergent analytic coefficient
module must vanish if all leading positions of the module are covered
by the selected actual original leading vectors. No Noetherian premise. -/
theorem paperMultiComplementRemainder_zero_dot {n m : ℕ}
    (M : Set (PaperMultiTermDot n m→ℝ)) (hM : PaperMultiConvergentModuleDot M)
    (F : Finset (PaperMultiTermDot n m))
    (g : F→PaperMultiTermDot n m→ℝ)
    (hg : ∀ p : F, g p∈M)
    (hCover : ∀ f∈M,∀ l, paperMultiLeadingDot f l →
      ∃ p∈F,paperMultiTermDividesDot p l)
    (f : PaperMultiTermDot n m→ℝ) (hf : f∈M)
    (q : F→PaperMultiExponentDot n→ℝ) (hq : ∀ p,paperMultiConvergentScalarDot (q p))
    (r : PaperMultiTermDot n m→ℝ)
    (hEq : ∀ k,(∑ p : F, paperMultiCauchyCoeffDot (q p) (fun a => g p a/g p p.1) k)+r k=f k)
    (hR : ∀ k,(∃ p : F,paperMultiTermDividesDot p.1 k) → r k=0) :
    r=0 := by
  classical
  let P (p : F) := paperMultiCauchyCoeffDot (q p) (fun a => g p a/g p p.1)
  have hP (p : F) : P p∈M :=
    hM.cauchy_mem (q p) (hq p) _ (paperMultiConvergentModule_normalized_mem_dot hM (g p) (hg p) p.1)
  have hSum : (∑ p : F, P p)∈M :=
    paperMultiConvergentModule_finset_sum_mem_dot hM Finset.univ P (fun p _ => hP p)
  have hSub : f+ -(∑ p : F,P p)∈M :=
    hM.add_mem f hf _ (hM.neg_mem _ hSum)
  have he : r=f+ -(∑ p : F,P p) := by
    funext k
    change r k=f k+ -(∑ p : F,P p) k
    simp only [Finset.sum_apply]
    have h := hEq k
    change (∑ p : F,P p k)+r k=f k at h
    linarith
  have hr : r∈M := he.symm ▸ hSub
  by_contra hne
  have hNonzero : ∃ l,r l≠0 := by
    by_contra hn
    apply hne
    funext l
    by_contra hl
    exact hn ⟨l,hl⟩
  obtain ⟨l,hl⟩ := paperMultiLeading_exists_dot r hNonzero
  obtain ⟨p,hp,hdiv⟩ := hCover r hr l hl
  exact hl.1 (hR l ⟨⟨p,hp⟩,hdiv⟩)

/-- The same continuous actual weighted ℓ¹ remainder operator vanishes on
every input whose unweighted convergent coefficient array belongs to the
module. This is stronger than a separate division for each input radius and
is the continuous closure needed for the infinitely many Taylor terms. -/
theorem paperMultiWeightedModule_remainder_zero_dot {n m : ℕ}
    (M : Set (PaperMultiTermDot n m→ℝ)) (hM : PaperMultiConvergentModuleDot M)
    (F : Finset (PaperMultiTermDot n m))
    (g : F→PaperMultiTermDot n m→ℝ)
    (hg : ∀ p : F,g p∈M ∧ paperMultiLeadingDot (g p) p.1)
    (hCover : ∀ f∈M,∀ l,paperMultiLeadingDot f l →
      ∃ p∈F,paperMultiTermDividesDot p l)
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0<t) (htone : t≤1)
    (hS : ∀ p : F,Summable (fun k => |paperMultiNormalizedTailDot (g p) p.1 k| *
      t^paperMultiWeightedOrderDot w k))
    (hSmall : ∀ p : F,
      (∑' k, |paperMultiNormalizedTailDot (g p) p.1 k| *t^paperMultiWeightedOrderDot w k) ≤
        (1/2:ℝ)*t^paperMultiWeightedOrderDot w p.1) :
    ∃ D R : PaperRealL1Dot (PaperMultiTermDot n m) →L[ℝ]
        PaperRealL1Dot (PaperMultiTermDot n m),
      (∀ x p,paperMultiConvergentScalarDot
        (paperMultiUnweightQuotientDot w t p.1 (paperMultiConeQuotientDot F p (D x)))) ∧
      (∀ x k,
        (∑ p : F,paperMultiCauchyCoeffDot
          (paperMultiUnweightQuotientDot w t p.1 (paperMultiConeQuotientDot F p (D x)))
          (fun a => g p a/g p p.1) k)+paperMultiUnweightVectorDot w t (R x) k=
        paperMultiUnweightVectorDot w t x k) ∧
      (∀ x, paperMultiUnweightVectorDot w t x ∈M → R x=0) ∧
      (∀ x, ‖R x‖≤2*‖x‖) := by
  classical
  obtain ⟨D,R,hq,_,hEq,hComp,_,hNorm⟩ :=
    paperMultiWeightedDivision_exact_convergent_coeff_dot F g (fun p => (hg p).2)
      w t ht htone hS hSmall
  refine ⟨D,R,hq,hEq,?_,hNorm⟩
  intro x hx
  let q (p : F) := paperMultiUnweightQuotientDot w t p.1
    (paperMultiConeQuotientDot F p (D x))
  let r := paperMultiUnweightVectorDot w t (R x)
  have hr : r=0 := paperMultiComplementRemainder_zero_dot M hM F g (fun p => (hg p).1)
    hCover (paperMultiUnweightVectorDot w t x) hx q (hq x) r (hEq x) (hComp x)
  apply lp.ext
  funext k
  change R x k=0
  rw [← paperMultiUnweightVector_restore_dot w t ht (R x) k]
  have hk := congrFun hr k
  change paperMultiUnweightVectorDot w t (R x) k=0 at hk
  rw [hk,zero_mul]

/-- Actual convergent real-analytic coefficient modules are finitely
generated. We construct the finite leading family and prove the quotient
decomposition for each member, rather than assume noetherianity. -/
theorem paperMultiConvergentModule_finite_leads_generate_dot {n m : ℕ}
    (M : Set (PaperMultiTermDot n m→ℝ)) (hM : PaperMultiConvergentModuleDot M) :
    ∃ (F : Finset (PaperMultiTermDot n m)) (g : F→PaperMultiTermDot n m→ℝ),
      (∀ p : F,g p∈M ∧ paperMultiLeadingDot (g p) p.1) ∧
      (∀ f∈M,∀ l,paperMultiLeadingDot f l → ∃ p∈F,paperMultiTermDividesDot p l) ∧
      ∀ f∈M,∃ q : F→PaperMultiExponentDot n→ℝ,
        (∀ p,paperMultiConvergentScalarDot (q p)) ∧
        ∀ k,(∑ p : F,paperMultiCauchyCoeffDot (q p) (fun a => g p a/g p p.1) k)=f k := by
  obtain ⟨F,g,hg,hCover⟩ := paperMultiDiagram_finite_original_leads_dot M
  refine ⟨F,g,hg,hCover,?_⟩
  intro f hf
  obtain ⟨q,r,hq,_,hEq,hR⟩ := paperMultiConvergentArray_division_dot F g
    (fun p => (hg p).2) (fun p => hM.convergent (g p) (hg p).1) f (hM.convergent f hf)
  have hz : r=0 := paperMultiComplementRemainder_zero_dot M hM F g
    (fun p => (hg p).1) hCover f hf q hq r hEq hR
  refine ⟨q,hq,?_⟩
  intro k
  simpa only [hz,Pi.zero_apply,add_zero] using hEq k

/-- Finite ORIGINAL vector generators, not arbitrary analytic replacements.
The finitely many leading vectors of the generated module have literal
finite-list representations in S; collect those original members once. -/
theorem paperMultiGenerated_finite_original_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m→ℝ))
    (hS : ∀ f∈S,paperMultiConvergentArrayDot f) :
    ∃ T : Finset (PaperMultiTermDot n m→ℝ),
      (∀ f∈T,f∈S) ∧ paperMultiGeneratedDot S = paperMultiGeneratedDot (T : Set _) := by
  classical
  let M := paperMultiGeneratedDot S
  have hM : PaperMultiConvergentModuleDot M := paperMultiGenerated_is_module_dot S hS
  obtain ⟨F,g,hg,_,hGen⟩ := paperMultiConvergentModule_finite_leads_generate_dot M hM
  let L (p : F) : PaperMultiCombinationDot n m := Classical.choose ((hg p).1)
  have hL (p : F) :
      (∀ a∈L p,paperMultiConvergentScalarDot a.1 ∧ a.2∈S) ∧
        paperMultiCombinationEvalDot (L p)=g p :=
    Classical.choose_spec ((hg p).1)
  let T : Finset (PaperMultiTermDot n m→ℝ) :=
    Finset.univ.biUnion (fun p : F => ((L p).map Prod.snd).toFinset)
  have hTS : ∀ f∈T,f∈S := by
    intro f hf
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact ((hL p).1 a ha).2
  have hgT (p : F) : g p∈paperMultiGeneratedDot (T : Set _) := by
    refine ⟨L p,?_,(hL p).2⟩
    intro a ha
    refine ⟨((hL p).1 a ha).1,?_⟩
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
  have hMT := paperMultiGenerated_is_module_dot (T : Set (PaperMultiTermDot n m→ℝ))
    (fun f hf => hS f (hTS f hf))
  refine ⟨T,hTS,Set.Subset.antisymm ?_ (paperMultiGenerated_mono_dot (fun f hf => hTS f hf))⟩
  intro f hf
  obtain ⟨q,hq,heq⟩ := hGen f hf
  let P (p : F) := paperMultiCauchyCoeffDot (q p) (fun a => g p a/g p p.1)
  have hP (p : F) : P p∈paperMultiGeneratedDot (T : Set _) :=
    hMT.cauchy_mem (q p) (hq p) _
      (paperMultiConvergentModule_normalized_mem_dot hMT (g p) (hgT p) p.1)
  have hSum : (∑ p : F,P p)∈paperMultiGeneratedDot (T : Set _) :=
    paperMultiConvergentModule_finset_sum_mem_dot hMT Finset.univ P (fun p _ => hP p)
  have he : (∑ p : F,P p)=f := by
    funext k
    simp only [Finset.sum_apply]
    exact heq k
  exact he ▸ hSum

#print axioms paperMultiConvergentModule_normalized_mem_dot
#print axioms paperMultiComplementRemainder_zero_dot
#print axioms paperMultiWeightedModule_remainder_zero_dot
#print axioms paperMultiConvergentModule_finite_leads_generate_dot
#print axioms paperMultiGenerated_finite_original_dot

end Wigner.SupplementPV.AnalyticGerms
