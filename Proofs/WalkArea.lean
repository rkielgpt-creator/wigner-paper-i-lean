module
public import WalkWeylDefs

@[expose] public section

/-!
# Alternating steps, endpoint and signed area
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded planar
team's walk.tex 18-29 and 59-66 at cb87dfbe.

Index zero in the list of samples is the manuscript's first sample after the
center. Area counts pairs of positions, so repeated steps retain multiplicity.
-/

noncomputable section
namespace Wigner.Walk

/-- The center is separate from the ordered list of samples. -/
def steps (c : ℂ) (zs : List ℂ) : List ℂ :=
  List.ofFn fun j : Fin zs.length => (-1 : ℂ) ^ j.val * (zs.get j - c)

@[simp] theorem steps_nil (c : ℂ) : steps c [] = [] := by
  simp [steps]

@[simp] theorem length_steps (c : ℂ) (zs : List ℂ) :
    (steps c zs).length = zs.length := List.length_ofFn

theorem get_steps (c : ℂ) (zs : List ℂ) (j : Fin zs.length) :
    (steps c zs).get (j.cast (length_steps c zs).symm) = (-1 : ℂ) ^ j.val * (zs.get j - c) := by
  unfold steps
  rw [List.get_ofFn]
  rfl

theorem steps_cons (c z : ℂ) (zs : List ℂ) :
    steps c (z :: zs) = (z - c) :: (steps c zs).map Neg.neg := by
  unfold steps
  rw [List.ofFn_succ, List.map_ofFn]
  simp [Function.comp_def, pow_succ, List.get_eq_getElem]

theorem steps_sum (c : ℂ) (zs : List ℂ) :
    (steps c zs).sum = ∑ j : Fin zs.length, (-1 : ℂ) ^ j.val * (zs.get j - c) :=
  List.sum_ofFn

theorem steps_sum_cons (c z : ℂ) (zs : List ℂ) :
    (steps c (z :: zs)).sum = z - c - (steps c zs).sum := by
  rw [steps_cons, List.sum_cons, sub_eq_add_neg (z - c), List.sum_neg]

/-- The squared distance to the endpoint, denoted by Xₖ. -/
def endpointSq (c : ℂ) (zs : List ℂ) : ℝ := ‖(steps c zs).sum‖ ^ 2

@[simp] theorem endpointSq_nil (c : ℂ) : endpointSq c [] = 0 := by
  simp [endpointSq]

theorem endpointSq_nonneg (c : ℂ) (zs : List ℂ) : 0 ≤ endpointSq c zs :=
  sq_nonneg _

theorem endpointSq_eq_sum (c : ℂ) (zs : List ℂ) :
    endpointSq c zs = ‖∑ j : Fin zs.length, (-1 : ℂ) ^ j.val * (zs.get j - c)‖ ^ 2 := by
  rw [endpointSq, steps_sum]

/-- Signed area after closing the walk to the origin by a straight segment. -/
def area (vs : List ℂ) : ℝ :=
  (∑ i : Fin vs.length, ∑ j : Fin vs.length,
    if i < j then wedge (vs.get i) (vs.get j) else 0) / 2

@[simp] theorem area_nil : area [] = 0 := by
  simp [area]

theorem area_ofFn {n : ℕ} (v : Fin n → ℂ) :
    area (List.ofFn v) = (∑ i : Fin n, ∑ j : Fin n with i < j, wedge (v i) (v j)) / 2 := by
  unfold area
  simp only [Finset.sum_filter]
  congr 1
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
  simp only [List.get_ofFn, finCongr_apply, Fin.cast_lt_cast]

theorem area_steps_eq_sum (c : ℂ) (zs : List ℂ) :
    area (steps c zs) = (∑ i : Fin zs.length, ∑ j : Fin zs.length with i < j,
      wedge ((-1 : ℂ) ^ i.val * (zs.get i - c)) ((-1 : ℂ) ^ j.val * (zs.get j - c))) / 2 :=
  area_ofFn _

private theorem sum_wedge_get (a : ℂ) (vs : List ℂ) :
    (∑ j : Fin vs.length, wedge a (vs.get j)) = wedge a vs.sum := by
  have h : vs.sum = ∑ j : Fin vs.length, vs.get j := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [h]
  simp only [wedge, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_sub_distrib]

theorem area_cons (a : ℂ) (vs : List ℂ) :
    area (a :: vs) = wedge a vs.sum / 2 + area vs := by
  unfold area
  rw [← sum_wedge_get a vs]
  simp [Fin.sum_univ_succ, List.get_eq_getElem, Fin.succ_pos, Fin.succ_lt_succ_iff, add_div]

theorem area_neg (vs : List ℂ) : area (vs.map Neg.neg) = area vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [List.map_cons, area_cons, area_cons, ih]
    have hs : (vs.map Neg.neg).sum = -vs.sum := (List.sum_neg vs).symm
    simp [hs, wedge]

theorem area_steps_cons (c z : ℂ) (zs : List ℂ) :
    area (steps c (z :: zs)) = -wedge (z - c) (steps c zs).sum / 2 + area (steps c zs) := by
  rw [steps_cons, area_cons, area_neg]
  have hs : ((steps c zs).map Neg.neg).sum = -(steps c zs).sum :=
    (List.sum_neg _).symm
  rw [hs]
  simp [wedge]
  ring

#print axioms get_steps
#print axioms steps_cons
#print axioms steps_sum_cons
#print axioms endpointSq_eq_sum
#print axioms area_steps_eq_sum
#print axioms area_cons
#print axioms area_neg
#print axioms area_steps_cons

end Wigner.Walk
