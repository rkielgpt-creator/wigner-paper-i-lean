module
public import WignerSupplementMultivariateActualConvergentCauchyGermDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators Classical Topology

theorem paperMultiConvergentArray_zero_dot {n m : ℕ} :
    paperMultiConvergentArrayDot (0 : PaperMultiTermDot n m → ℝ) :=
  ⟨1,zero_lt_one,by simp⟩

theorem paperMultiConvergentArray_add_dot {n m : ℕ}
    {f g : PaperMultiTermDot n m → ℝ}
    (hf : paperMultiConvergentArrayDot f) (hg : paperMultiConvergentArrayDot g) :
    paperMultiConvergentArrayDot (f+g) := by
  obtain ⟨r,hr,hs⟩ := hf
  obtain ⟨s,hspos,ht⟩ := hg
  let t := min r s
  have hpos : 0<t := lt_min hr hspos
  have hsf : Summable (fun k => |f k| *t^paperMultiTotalDegreeDot k.1) :=
    hs.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpos.le (min_le_left _ _) _) (abs_nonneg _))
  have hsg : Summable (fun k => |g k| *t^paperMultiTotalDegreeDot k.1) :=
    ht.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpos.le (min_le_right _ _) _) (abs_nonneg _))
  refine ⟨t,hpos,(hsf.add hsg).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)⟩
  change |f k+g k| *t^paperMultiTotalDegreeDot k.1 ≤
    |f k| *t^paperMultiTotalDegreeDot k.1+|g k| *t^paperMultiTotalDegreeDot k.1
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem paperMultiConvergentArray_neg_dot {n m : ℕ}
    {f : PaperMultiTermDot n m → ℝ} (hf : paperMultiConvergentArrayDot f) :
    paperMultiConvergentArrayDot (-f) := by
  obtain ⟨r,hr,hS⟩ := hf
  exact ⟨r,hr,by simpa only [Pi.neg_apply,abs_neg] using hS⟩

theorem paperMultiConvergentScalar_neg_dot {n : ℕ}
    {f : PaperMultiExponentDot n → ℝ} (hf : paperMultiConvergentScalarDot f) :
    paperMultiConvergentScalarDot (-f) := by
  obtain ⟨r,hr,hS⟩ := hf
  exact ⟨r,hr,by simpa only [Pi.neg_apply,abs_neg] using hS⟩

noncomputable def paperMultiScalarConstDot (n : ℕ) (c : ℝ) : PaperMultiExponentDot n → ℝ :=
  fun u => if u=0 then c else 0

theorem paperMultiScalarConst_convergent_dot (n : ℕ) (c : ℝ) :
    paperMultiConvergentScalarDot (paperMultiScalarConstDot n c) := by
  classical
  refine ⟨1,zero_lt_one,?_⟩
  have hzero (u : PaperMultiExponentDot n) (hu : u≠0) :
      |paperMultiScalarConstDot n c u| *(1:ℝ)^paperMultiTotalDegreeDot u=0 := by
    simp [paperMultiScalarConstDot,hu]
  exact (hasSum_single (0:PaperMultiExponentDot n) hzero).summable

theorem paperMultiCauchy_const_left_dot {n m : ℕ}
    (c : ℝ) (f : PaperMultiTermDot n m→ℝ) :
    paperMultiCauchyCoeffDot (paperMultiScalarConstDot n c) f = c • f := by
  classical
  funext k
  unfold paperMultiCauchyCoeffDot
  rw [Finset.sum_eq_single 0]
  · have hz : k.1 - 0 = k.1 := funext fun _ => Nat.sub_zero _
    simp [paperMultiScalarConstDot,Pi.smul_apply,smul_eq_mul,hz]
  · intro u _ hu
    simp [paperMultiScalarConstDot,hu]
  · intro h
    exact (h ((paperMultiDownset_mem_dot _ _).mpr (fun _ => Nat.zero_le _))).elim

theorem paperMultiCauchy_zero_right_dot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) :
    paperMultiCauchyCoeffDot A (0 : PaperMultiTermDot n m→ℝ)=0 := by
  funext k
  simp [paperMultiCauchyCoeffDot]

theorem paperMultiCauchy_add_right_dot {n m : ℕ}
    (A : PaperMultiExponentDot n→ℝ) (f g : PaperMultiTermDot n m→ℝ) :
    paperMultiCauchyCoeffDot A (f+g) =
      paperMultiCauchyCoeffDot A f+paperMultiCauchyCoeffDot A g := by
  funext k
  simp only [paperMultiCauchyCoeffDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem paperMultiCauchy_neg_left_dot {n m : ℕ}
    (A : PaperMultiExponentDot n→ℝ) (g : PaperMultiTermDot n m→ℝ) :
    paperMultiCauchyCoeffDot (-A) g = -paperMultiCauchyCoeffDot A g := by
  funext k
  simp only [paperMultiCauchyCoeffDot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- Associativity for actual convergent coefficients follows from exact
germ multiplication and actual analytic coefficient uniqueness. -/
theorem paperMultiCauchy_assoc_dot {n m : ℕ}
    (A B : PaperMultiExponentDot n→ℝ) (g : PaperMultiTermDot n m→ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentScalarDot B)
    (hg : paperMultiConvergentArrayDot g) :
    paperMultiCauchyCoeffDot A (paperMultiCauchyCoeffDot B g) =
      paperMultiCauchyCoeffDot (paperMultiScalarCauchyDot A B) g := by
  have hBg := paperMultiCauchyCoeff_convergent_dot B g hB hg
  have hAB := paperMultiScalarCauchy_convergent_dot A B hA hB
  apply paperMultiVectorEval_germ_injective_dot _ _
    (paperMultiCauchyCoeff_convergent_dot _ _ hA hBg)
    (paperMultiCauchyCoeff_convergent_dot _ _ hAB hg)
  filter_upwards [paperMultiCauchyCoeff_eval_germ_dot A _ hA hBg,
    paperMultiCauchyCoeff_eval_germ_dot B g hB hg,
    paperMultiScalarCauchy_eval_germ_dot A B hA hB,
    paperMultiCauchyCoeff_eval_germ_dot _ g hAB hg] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃,smul_smul]

theorem paperMultiScalarConst_eval_dot (n : ℕ) (c : ℝ) (x : Fin n→ℝ) :
    paperMultiScalarEvalDot (paperMultiScalarConstDot n c) x = c := by
  classical
  rw [paperMultiScalarEvalDot,tsum_eq_single 0]
  · simp [paperMultiScalarConstDot,paperMultiMonomialDot]
  · intro u hu
    simp [paperMultiScalarConstDot,hu]

theorem paperMultiVectorEval_add_germ_dot {n m : ℕ}
    {f g : PaperMultiTermDot n m→ℝ}
    (hf : paperMultiConvergentArrayDot f) (hg : paperMultiConvergentArrayDot g) :
    paperMultiVectorEvalDot (f+g) =ᶠ[𝓝 0]
      (fun x => paperMultiVectorEvalDot f x+paperMultiVectorEvalDot g x) := by
  obtain ⟨r,hr,hs⟩ := hf
  obtain ⟨s,hspos,ht⟩ := hg
  let t := min r s
  have hpos : 0<t := lt_min hr hspos
  have hsf : Summable (fun k => |f k| *t^paperMultiTotalDegreeDot k.1) :=
    hs.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (min_le_left _ _) _) (abs_nonneg _))
  have hsg : Summable (fun k => |g k| *t^paperMultiTotalDegreeDot k.1) :=
    ht.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le (min_le_right _ _) _) (abs_nonneg _))
  filter_upwards [Metric.ball_mem_nhds (0:(Fin n→ℝ)) hpos] with x hx
  have hx' : ‖x‖≤t := le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  funext j
  have hfj : Summable (fun u : PaperMultiExponentDot n => |f (u,j)| *t^paperMultiTotalDegreeDot u) :=
    hsf.comp_injective (i := fun u : PaperMultiExponentDot n => (u,j))
      (fun _ _ h => congrArg Prod.fst h)
  have hgj : Summable (fun u : PaperMultiExponentDot n => |g (u,j)| *t^paperMultiTotalDegreeDot u) :=
    hsg.comp_injective (i := fun u : PaperMultiExponentDot n => (u,j))
      (fun _ _ h => congrArg Prod.fst h)
  have hF : Summable (fun u => f (u,j)*paperMultiMonomialDot u x) :=
    .of_norm (by simpa only [Real.norm_eq_abs] using
      paperMultiScalarEval_summable_dot (fun u => f (u,j)) hfj x hx')
  have hG : Summable (fun u => g (u,j)*paperMultiMonomialDot u x) :=
    .of_norm (by simpa only [Real.norm_eq_abs] using
      paperMultiScalarEval_summable_dot (fun u => g (u,j)) hgj x hx')
  change (∑' u, (f (u,j)+g (u,j))*paperMultiMonomialDot u x)=
    (∑' u, f (u,j)*paperMultiMonomialDot u x)+(∑' u, g (u,j)*paperMultiMonomialDot u x)
  simp only [add_mul]
  exact hF.tsum_add hG

theorem paperMultiVectorEval_neg_germ_dot {n m : ℕ}
    {f : PaperMultiTermDot n m→ℝ} (hf : paperMultiConvergentArrayDot f) :
    paperMultiVectorEvalDot (-f) =ᶠ[𝓝 0] (fun x => -paperMultiVectorEvalDot f x) := by
  obtain ⟨r,hr,hs⟩ := hf
  filter_upwards [Metric.ball_mem_nhds (0:(Fin n→ℝ)) hr] with x hx
  have hx' : ‖x‖≤r := le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  funext j
  have hfj : Summable (fun u : PaperMultiExponentDot n => |f (u,j)| *r^paperMultiTotalDegreeDot u) :=
    hs.comp_injective (i := fun u : PaperMultiExponentDot n => (u,j))
      (fun _ _ h => congrArg Prod.fst h)
  have hF : Summable (fun u => f (u,j)*paperMultiMonomialDot u x) :=
    .of_norm (by simpa only [Real.norm_eq_abs] using
      paperMultiScalarEval_summable_dot (fun u => f (u,j)) hfj x hx')
  change (∑' u, (-f (u,j))*paperMultiMonomialDot u x)=
    -(∑' u, f (u,j)*paperMultiMonomialDot u x)
  simp only [neg_mul]
  exact hF.hasSum.neg.tsum_eq

/-- A module of actual convergent coefficient arrays; these are precisely
the usual scalar multiplication and additive closure conditions for the
corresponding real-analytic germs, not any finite-generation assumption. -/
structure PaperMultiConvergentModuleDot {n m : ℕ}
    (M : Set (PaperMultiTermDot n m→ℝ)) : Prop where
  convergent : ∀ f∈M, paperMultiConvergentArrayDot f
  zero_mem : (0 : PaperMultiTermDot n m→ℝ) ∈ M
  add_mem : ∀ f∈M, ∀ g∈M, f+g∈M
  neg_mem : ∀ f∈M, -f∈M
  cauchy_mem : ∀ A, paperMultiConvergentScalarDot A → ∀ f∈M, paperMultiCauchyCoeffDot A f∈M

theorem paperMultiConvergentModule_finset_sum_mem_dot {n m : ℕ} {I : Type*}
    {M : Set (PaperMultiTermDot n m→ℝ)} (hM : PaperMultiConvergentModuleDot M)
    (s : Finset I) (f : I→PaperMultiTermDot n m→ℝ) (hf : ∀ i∈s, f i∈M) :
    (∑ i∈s,f i)∈M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hM.zero_mem
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hM.add_mem (f i) (hf i (Finset.mem_insert_self _ _)) _
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A literal finite list of original vectors and convergent scalar
coefficients. Equality to the represented array is part of membership. -/
abbrev PaperMultiCombinationDot (n m : ℕ) :=
  List ((PaperMultiExponentDot n→ℝ) × (PaperMultiTermDot n m→ℝ))

noncomputable def paperMultiCombinationEvalDot {n m : ℕ} (L : PaperMultiCombinationDot n m) :
    PaperMultiTermDot n m→ℝ :=
  (L.map (fun p => paperMultiCauchyCoeffDot p.1 p.2)).sum

theorem paperMultiCombination_cons_dot {n m : ℕ}
    (p : (PaperMultiExponentDot n→ℝ) × (PaperMultiTermDot n m→ℝ))
    (L : PaperMultiCombinationDot n m) :
    paperMultiCombinationEvalDot (p::L) =
      paperMultiCauchyCoeffDot p.1 p.2 + paperMultiCombinationEvalDot L := rfl

def paperMultiGeneratedDot {n m : ℕ} (S : Set (PaperMultiTermDot n m→ℝ)) :
    Set (PaperMultiTermDot n m→ℝ) :=
  {f | ∃ L : PaperMultiCombinationDot n m,
    (∀ p∈L,paperMultiConvergentScalarDot p.1 ∧ p.2∈S) ∧
      paperMultiCombinationEvalDot L=f}

theorem paperMultiCombination_convergent_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m→ℝ)) (hS : ∀ f∈S, paperMultiConvergentArrayDot f)
    (L : PaperMultiCombinationDot n m)
    (hL : ∀ p∈L, paperMultiConvergentScalarDot p.1 ∧ p.2∈S) :
    paperMultiConvergentArrayDot (paperMultiCombinationEvalDot L) := by
  induction L with
  | nil => exact paperMultiConvergentArray_zero_dot
  | cons p L ih =>
      have hp := hL p List.mem_cons_self
      rw [paperMultiCombination_cons_dot]
      exact paperMultiConvergentArray_add_dot
        (paperMultiCauchyCoeff_convergent_dot p.1 p.2 hp.1 (hS p.2 hp.2))
        (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))

theorem paperMultiCombination_cauchy_left_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m→ℝ)) (hS : ∀ f∈S,paperMultiConvergentArrayDot f)
    (A : PaperMultiExponentDot n→ℝ) (hA : paperMultiConvergentScalarDot A)
    (L : PaperMultiCombinationDot n m)
    (hL : ∀ p∈L,paperMultiConvergentScalarDot p.1 ∧ p.2∈S) :
    paperMultiCombinationEvalDot (L.map (fun p => (paperMultiScalarCauchyDot A p.1,p.2))) =
      paperMultiCauchyCoeffDot A (paperMultiCombinationEvalDot L) := by
  induction L with
  | nil => exact (paperMultiCauchy_zero_right_dot (m:=m) A).symm
  | cons p L ih =>
      have hp := hL p List.mem_cons_self
      have ht (q) (hq : q∈L) := hL q (List.mem_cons_of_mem _ hq)
      rw [List.map_cons,paperMultiCombination_cons_dot,paperMultiCombination_cons_dot,
        paperMultiCauchy_add_right_dot,ih ht,paperMultiCauchy_assoc_dot A p.1 p.2 hA hp.1
          (hS p.2 hp.2)]

/-- The actual finite-linear-combination generated set is a module. In
particular nothing about the finite generation of an arbitrary module is
assumed in this construction. -/
theorem paperMultiGenerated_is_module_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m→ℝ)) (hS : ∀ f∈S,paperMultiConvergentArrayDot f) :
    PaperMultiConvergentModuleDot (paperMultiGeneratedDot S) := by
  have hMul : ∀ A, paperMultiConvergentScalarDot A → ∀ f∈paperMultiGeneratedDot S,
      paperMultiCauchyCoeffDot A f∈paperMultiGeneratedDot S := by
    intro A hA f hf
    obtain ⟨L,hL,rfl⟩ := hf
    refine ⟨L.map (fun p => (paperMultiScalarCauchyDot A p.1,p.2)),?_,?_⟩
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact ⟨paperMultiScalarCauchy_convergent_dot A p.1 hA (hL p hp).1,(hL p hp).2⟩
    · exact paperMultiCombination_cauchy_left_dot S hS A hA L hL
  refine ⟨?_,?_,?_,?_,hMul⟩
  · intro f hf
    obtain ⟨L,hL,rfl⟩ := hf
    exact paperMultiCombination_convergent_dot S hS L hL
  · exact ⟨[], by simp, rfl⟩
  · intro f hf g hg
    obtain ⟨L,hL,rfl⟩ := hf
    obtain ⟨K,hK,rfl⟩ := hg
    refine ⟨L++K,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hL p h
      · exact hK p h
    · simp only [paperMultiCombinationEvalDot,List.map_append,List.sum_append]
  · intro f hf
    have h := hMul (paperMultiScalarConstDot n (-1)) (paperMultiScalarConst_convergent_dot n (-1)) f hf
    rw [paperMultiCauchy_const_left_dot,neg_one_smul] at h
    exact h

theorem paperMultiGenerated_contains_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m→ℝ)) {f : PaperMultiTermDot n m→ℝ} (hf : f∈S) :
    f∈paperMultiGeneratedDot S := by
  refine ⟨[(paperMultiScalarConstDot n 1,f)],?_,?_⟩
  · intro p hp
    have he := List.mem_singleton.mp hp
    subst p
    exact ⟨paperMultiScalarConst_convergent_dot n 1,hf⟩
  · simp [paperMultiCombinationEvalDot,paperMultiCauchy_const_left_dot]

theorem paperMultiGenerated_mono_dot {n m : ℕ}
    {S T : Set (PaperMultiTermDot n m→ℝ)} (h : S⊆T) :
    paperMultiGeneratedDot S ⊆ paperMultiGeneratedDot T := by
  intro f hf
  obtain ⟨L,hL,he⟩ := hf
  exact ⟨L,fun p hp => ⟨(hL p hp).1,h (hL p hp).2⟩,he⟩

#print axioms paperMultiConvergentArray_add_dot
#print axioms paperMultiConvergentArray_neg_dot
#print axioms paperMultiScalarConst_convergent_dot
#print axioms paperMultiCauchy_const_left_dot
#print axioms paperMultiCauchy_add_right_dot
#print axioms paperMultiCauchy_assoc_dot
#print axioms paperMultiScalarConst_eval_dot
#print axioms paperMultiVectorEval_add_germ_dot
#print axioms paperMultiVectorEval_neg_germ_dot
#print axioms paperMultiConvergentModule_finset_sum_mem_dot
#print axioms paperMultiCombination_convergent_dot
#print axioms paperMultiCombination_cauchy_left_dot
#print axioms paperMultiGenerated_is_module_dot
#print axioms paperMultiGenerated_contains_dot
#print axioms paperMultiGenerated_mono_dot

end Wigner.SupplementPV.AnalyticGerms
