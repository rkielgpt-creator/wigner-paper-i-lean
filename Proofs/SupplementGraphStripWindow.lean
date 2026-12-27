module
public import SupplementGraphStripAmplitude

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff

variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

theorem compact_tube {E : Type*} [TopologicalSpace E] {K : Set E} (hk : IsCompact K)
    {p : E × ℝ → Prop} (h : ∀ u ∈ K, ∀ᶠ z in 𝓝 (u,(0:ℝ)), p z) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ K, ∀ y : ℝ, |y| ≤ r → p (u,y) := by
  have ht : K ×ˢ ({0} : Set ℝ) ⊆ interior {z | p z} := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have hh : y = 0 := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h _ hu)
  obtain ⟨A,B,_,hb,ha,hz,heb⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior ht
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds (hz (mem_singleton _)))
  refine ⟨r/2,by positivity,fun u hu y hy => ?_⟩
  have hy' : y ∈ B := hb' (by rw [mem_ball,Real.dist_eq,sub_zero];linarith)
  exact interior_subset (heb (show (u,y) ∈ A ×ˢ B from ⟨ha hu,hy'⟩))

theorem sphere_ne_zero (hu : u ∈ sphere (0:ℝ × ℝ) 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

theorem strip_window (hp : P.PosDef) (Q : Mat d) {V : Set (Mat d)}
    (hV : V ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ y : ℝ, |y| ≤ r →
      IsUnit (denominator P Q u y).det ∧ IsUnit (stripCurve P Q u y + 1).det ∧
      stripCurve P Q u y ∈ V := by
  let W := fun p : (ℝ × ℝ) × ℝ =>
    IsUnit (denominator P Q p.1 p.2).det ∧ IsUnit (stripCurve P Q p.1 p.2 + 1).det ∧
    stripCurve P Q p.1 p.2 ∈ V
  apply compact_tube (p := W) (isCompact_sphere _ _)
  intro u hu
  have hn := sphere_ne_zero hu
  have hi := denominator_axis hp Q hn
  have ht : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => denominator P Q p.1 p.2) (u,0) := by
    unfold denominator pencil mix
    fun_prop
  have hc : Tendsto (Function.uncurry (stripCurve P Q)) (𝓝 (u,(0:ℝ))) (𝓝 1) := by
    simpa only [Function.uncurry_apply_pair,stripCurve_zero hp Q hn] using!
      (stripCurve_analytic hp hn hi).continuousAt.tendsto
  have h₁ : IsUnit (1+1 : Mat d) := by
    have h' : IsUnit ((1:ℝ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using h'.map (algebraMap ℝ (Mat d))
  have hw := (hc.add (tendsto_const_nhds (x := (1:Mat d)))).eventually
    (Units.isOpen.eventually_mem h₁)
  filter_upwards [ht.eventually (Units.isOpen.eventually_mem
    ((Matrix.isUnit_iff_isUnit_det _).mpr hi)),hw,hc hV] with p hd hb hv
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp hd,(Matrix.isUnit_iff_isUnit_det _).mp hb,hv⟩

#print axioms strip_window
end Flandrin.Graph
