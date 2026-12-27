module
public import SupplementGraphFundamental

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set

def JointAt (D : Curve d) (x : ℝ) :=
  ∀ z : FockH d, ContinuousAt (fun p : FockH d × ℝ => D p.2 p.1) (z,x)

theorem core_derivative {F D : Curve d} {x : ℝ} (hd : 0 < d)
    (h : ∀ᶠ t in 𝓝 x, DerivCore F D t ∧ JointAt D t) (v : FockH d) :
    HasDerivAt (fun t => F t v) (D x v) x := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  rw [Real.closedBall_eq_Icc] at hb
  let p (t : ℝ) := min (max t (x-r)) (x+r)
  have hp (t : ℝ) : p t ∈ Icc (x-r) (x+r) :=
    ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
  have he {t : ℝ} (ht : t ∈ Icc (x-r) (x+r)) : p t = t :=
    by unfold p; rw [max_eq_left ht.1,min_eq_left ht.2]
  have hx : x ∈ Icc (x-r) (x+r) := ⟨by linarith,by linarith⟩
  let A (t : ℝ) := D (p t)
  have hc : Joint A := by
    have hf : Continuous (fun q : FockH d × ℝ => (q.1,p q.2)) := by unfold p; fun_prop
    apply continuous_iff_continuousAt.mpr
    rintro ⟨z,t⟩
    exact ((hb (hp t)).2 z).comp (x := (z,t)) (f := fun q : FockH d × ℝ => (q.1,p q.2)) hf.continuousAt
  have hd' := (intervalIntegral.integral_hasDerivAt_right (a := x) (b := x)
    IntervalIntegrable.refl ((hc.eval v).stronglyMeasurableAtFilter _ _)
    (hc.eval v).continuousAt).add_const (F x v)
  change HasDerivAt _ (A x v) _ at hd'
  rw [show A x = D x from congrArg D (he hx)] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (show x-r < x by linarith) (show x < x+r by linarith)] with t ht
  have hk (s : ℝ) (hs : s ∈ uIcc x t) : DerivCore F A s := by
    have hh := (ordConnected_Icc.uIcc_subset hx ht) hs
    change DerivCore F A s
    intro z w
    rw [show A s = D s from congrArg D (he hh)]
    exact (hb hh).1 z w
  simp only [fundamental_full hd hc hk,sub_add_cancel]

#print axioms core_derivative
end Flandrin.Graph
