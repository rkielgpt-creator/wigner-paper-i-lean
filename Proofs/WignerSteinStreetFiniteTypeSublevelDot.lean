module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Elementary quantitative one-dimensional finite-type sublevel
bound. Use 2^m separated samples and repeatedly pair disjoint adjacent
intervals; the mean value theorem preserves a uniform gap at every
level. This avoids assuming a polynomial divided-differences or
oscillatory-integral theorem. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory
open scoped ENNReal ContDiff

def separatedSamples {N : ℕ} (a b δ : ℝ) (x : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc a b) ∧ ∀ i j, i<j → x i+δ ≤ x j

theorem mvt_small_derivative_pair_exact {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    {x y δ E : ℝ} (hδ : 0 < δ) (hxy : x+δ ≤ y)
    (hE : 0 ≤ E) (hx : |f x| ≤ E) (hy : |f y| ≤ E) :
    ∃ c ∈ Set.Ioo x y, |deriv f c| ≤ (2/δ)*E := by
  have hlt : x<y := by linarith
  obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  refine ⟨c,hc,?_⟩
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hlt)]
  have hnum : |f y-f x| ≤ 2*E := by
    calc
      _ ≤ |f y|+|f x| := by simpa using (abs_sub_le (f y) 0 (f x))
      _ ≤ _ := by linarith
  calc
    _ ≤ (2*E)/(y-x) := div_le_div_of_nonneg_right hnum (sub_nonneg.mpr hlt.le)
    _ ≤ (2*E)/δ := div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
    _ = _ := by ring

theorem separated_samples_half (m : ℕ) {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    {a b δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (x : Fin (2^(m+1))→ℝ) (hs : separatedSamples a b δ x)
    (hsmall : ∀ i, |f (x i)| ≤ E) :
    ∃ y : Fin (2^m)→ℝ, separatedSamples a b δ y ∧
      ∀ i, |deriv f (y i)| ≤ (2/δ)*E := by
  let L (i : Fin (2^m)) : Fin (2^(m+1)) :=
    ⟨2*i.val,by rw [pow_succ]; omega⟩
  let R (i : Fin (2^m)) : Fin (2^(m+1)) :=
    ⟨2*i.val+1,by rw [pow_succ]; omega⟩
  have hLR (i : Fin (2^m)) : L i<R i := by change 2*i.val<2*i.val+1; omega
  have hpair (i : Fin (2^m)) :=
    mvt_small_derivative_pair_exact hf hδ (hs.2 (L i) (R i) (hLR i)) hE
      (hsmall (L i)) (hsmall (R i))
  choose y hy hyB using hpair
  refine ⟨y,⟨?_,?_⟩,hyB⟩
  · intro i
    exact ⟨(hs.1 (L i)).1.trans (hy i).1.le,(hy i).2.le.trans (hs.1 (R i)).2⟩
  · intro i j hij
    have hRL : R i<L j := by
      change 2*i.val+1<2*j.val
      have hh : i.val<j.val := hij
      omega
    have hsep := hs.2 (R i) (L j) hRL
    linarith [(hy i).2,(hy j).1]

/-- Full repeated mean value finite-type test. No claim about the size
of a sublevel set is needed for this deterministic statement. -/
theorem separated_samples_derivative (m : ℕ) {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    {a b δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (x : Fin (2^m)→ℝ) (hs : separatedSamples a b δ x)
    (hsmall : ∀ i, |f (x i)| ≤ E) :
    ∃ c ∈ Set.Icc a b, |iteratedDeriv m f c| ≤ (2/δ)^m*E := by
  induction m generalizing f E with
  | zero =>
    refine ⟨x 0,hs.1 0,?_⟩
    simpa using hsmall 0
  | succ m ih =>
    obtain ⟨y,hy,hyB⟩ := separated_samples_half m hf hδ hE x hs hsmall
    have hdf : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
    obtain ⟨c,hc,hbound⟩ := ih hdf (by positivity : 0 ≤ (2/δ)*E) y hy hyB
    refine ⟨c,hc,?_⟩
    rw [iteratedDeriv_succ']
    calc
      _ ≤ (2/δ)^m*((2/δ)*E) := hbound
      _ = _ := by rw [pow_succ]; ring

def pairwiseGap (δ : ℝ) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x≠y → δ ≤ |x-y|

theorem finite_ball_cover_bound (s : Finset ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    volume (⋃ x ∈ s,Metric.ball x δ) ≤ ENNReal.ofReal (s.card*(2*δ)) := by
  apply (measure_biUnion_finset_le s (fun x => Metric.ball x δ)).trans
  simp only [Real.volume_ball,Finset.sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (s.card:ℝ)),ENNReal.ofReal_natCast]

theorem exists_finite_separated_of_measure (S : Set ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hμ : ENNReal.ofReal (N*(2*δ)) < volume S) :
    ∃ s : Finset ℝ, s.card=N ∧ (↑s : Set ℝ) ⊆ S ∧ pairwiseGap δ s := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp [pairwiseGap]⟩
  | succ N ih =>
    have hN : ENNReal.ofReal (N*(2*δ))<volume S := by
      apply lt_of_le_of_lt _ hμ
      apply ENNReal.ofReal_le_ofReal
      push_cast
      nlinarith
    obtain ⟨s,hcard,hS,hgap⟩ := ih hN
    have hcover : ¬ S ⊆ ⋃ x ∈ s, Metric.ball x δ := by
      intro hc
      have h := (measure_mono hc).trans (finite_ball_cover_bound s hδ.le)
      rw [hcard] at h
      exact not_lt_of_ge h (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (by push_cast; nlinarith : (N:ℝ)*(2*δ) ≤ (N+1:ℕ)*(2*δ))) hμ)
    obtain ⟨x,hx,houtside⟩ := Set.not_subset.mp hcover
    have hx' : x ∉ s := by
      intro hs
      exact houtside (Set.mem_iUnion.2 ⟨x,Set.mem_iUnion.2 ⟨hs,Metric.mem_ball_self hδ⟩⟩)
    have hdist (y : ℝ) (hy : y ∈ s) : δ ≤ |x-y| := by
      apply le_of_not_gt
      intro h
      exact houtside (Set.mem_iUnion.2 ⟨y,Set.mem_iUnion.2 ⟨hy,by simpa [Metric.mem_ball,Real.dist_eq] using h⟩⟩)
    refine ⟨insert x s,by simp [hx',hcard],(by simpa using Set.insert_subset hx hS),?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax|ha'
    · subst a
      rcases Finset.mem_insert.mp hb with hbx|hb'
      · subst b; exact (hab rfl).elim
      · exact hdist b hb'
    · rcases Finset.mem_insert.mp hb with hbx|hb'
      · subst b
        simpa [abs_sub_comm] using hdist a ha'
      · exact hgap a ha' b hb' hab

theorem sorted_finset_samples (s : Finset ℝ) {a b δ : ℝ}
    (hs : (↑s : Set ℝ) ⊆ Set.Icc a b)
    (hgap : pairwiseGap δ s) :
    ∃ x : Fin s.card→ℝ, separatedSamples a b δ x ∧ ∀ i, x i∈s := by
  let l := s.sort
  have hl : l.length=s.card := s.length_sort (· ≤ ·)
  let x : Fin s.card→ℝ := fun i => l.get (Fin.cast hl.symm i)
  have hx (i : Fin s.card) : x i∈s := by
    apply (Finset.mem_sort (s:=s) (r:=(· ≤ ·))).mp
    exact List.get_mem l (Fin.cast hl.symm i)
  refine ⟨x,⟨fun i => hs (hx i),?_⟩,hx⟩
  intro i j hij
  have hlt : x i<x j := by
    have h := (Finset.sortedLT_sort s).pairwise.rel_get_of_lt
      (show (Fin.cast hl.symm i) < (Fin.cast hl.symm j) from hij)
    exact h
  have h := hgap (x i) (hx i) (x j) (hx j) hlt.ne
  rw [abs_of_neg (sub_neg.mpr hlt)] at h
  linarith

/-- Quantitative sublevel result in its elementary geometric-scale
form: provided epsilon*(2/delta)^m<c, the sublevel volume is bounded
by 2^m intervals of length 2*delta. This form is enough for the later
power-decay choice, and avoids a separate root-extraction lemma. -/
theorem finiteType_sublevel_bound {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) {a b δ E c : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (hder : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv m f x|)
    (hsmall : (2/δ)^m*E<c) :
    volume {x | x ∈ Set.Icc a b ∧ |f x| ≤ E} ≤ ENNReal.ofReal ((2^m:ℕ)*(2*δ)) := by
  by_contra! hcontra
  let S := {x | x∈Set.Icc a b ∧ |f x|≤E}
  obtain ⟨s,hcard,hS,hgap⟩ := exists_finite_separated_of_measure S (2^m) hδ hcontra
  obtain ⟨x,hx,hmem⟩ := sorted_finset_samples s (fun y hy => (hS hy).1) hgap
  let y : Fin (2^m)→ℝ := fun i => x (Fin.cast hcard.symm i)
  have hy : separatedSamples a b δ y := by
    refine ⟨fun i => hx.1 _,?_⟩
    intro i j hij
    exact hx.2 _ _ hij
  have hym (i : Fin (2^m)) : |f (y i)| ≤ E := (hS (hmem _)).2
  obtain ⟨z,hz,hzsmall⟩ := separated_samples_derivative m hf hδ hE y hy hym
  exact (not_lt_of_ge ((hder z hz).trans hzsmall)) hsmall

#print axioms mvt_small_derivative_pair_exact
#print axioms separated_samples_half
#print axioms separated_samples_derivative
#print axioms finite_ball_cover_bound
#print axioms exists_finite_separated_of_measure
#print axioms sorted_finset_samples
#print axioms finiteType_sublevel_bound

end WignerPaperISteinStreet
end
