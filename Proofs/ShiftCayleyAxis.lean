module
public import ShiftCayleyScaled

@[expose] public section

/-! Uniformity over all physical input bands from the derivative
of a single unshifted Cayley lift. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV ShiftArgs Set Metric
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d} {hd : 0 < d} {U : LocalFamily d}

open scoped Matrix.Norms.L2Operator in
theorem graphBound_nonneg (hd : 0 < d) (r : ℝ) : 0 ≤ graphBound hd r := by
  unfold graphBound
  positivity

theorem GeneratorLaw.axis (h : GeneratorLaw hd U P Q) (hP : P.PosDef) :
    ∃ r R L : ℝ, 0 < r ∧ 0 ≤ R ∧ 0 ≤ L ∧
      ∀ (δ y N : ℝ) (v : PhysicalH d), 0 < δ → δ ≤ r → |y| ≤ 2*δ →
      0 < N → ‖v‖ ≤ 1 → Band N v → axisShift hd U v δ y N R L := by
  obtain ⟨c,C,M,B,D,hc,hC,hm,_,hd',hdb,hf⟩ := coeff_bounds hd hP Q
  have hA : MatrixResolution hd (symbol hd) c C (graphBound hd (Real.sqrt (C/c))*c⁻¹) :=
    resolution hd hc hC
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hf.and h)
  refine ⟨min 1 (r/5),_,slopeCost (symbol hd) M,by positivity,
    show 0 ≤ graphBound hd (Real.sqrt (C/c))*c⁻¹ by
      exact mul_nonneg (graphBound_nonneg hd _) (inv_nonneg.mpr hc.le),
    by unfold slopeCost graphMapNorm;positivity,?_⟩
  intro δ y N v hδ hδ' hy hN hv hb
  obtain ⟨w,rfl,_⟩ := hb.graph_bound hd hN hv
  apply hA.axis
  intro a b ha hb' hn
  have hne : δ*a*(δ*b) ≠ 0 := by
    intro hz
    have h₀ : δ^3*a*b = 0 := by
      rw [show δ^3*a*b = δ*(δ*a*(δ*b)) by ring,hz,mul_zero]
    simp [h₀] at hn
    linarith
  have hbound (t : ℝ) (ht : t ∈ Icc (-5:ℝ) 5) :
      (δ*t,y,δ*a,δ*b) ∈ closedBall (0 : ShiftArgs) r := by
    have h5 : δ*5 ≤ r := by linarith [(le_min_iff.mp hδ').2]
    have h4 : δ*4 ≤ r := by linarith
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,
      abs_mul,abs_of_pos hδ]
    exact ⟨(mul_le_mul_of_nonneg_left (abs_le.mpr ht) hδ.le).trans h5,
      hy.trans (by linarith),
      (mul_le_mul_of_nonneg_left (abs_le.mpr ha) hδ.le).trans h4,
      (mul_le_mul_of_nonneg_left (abs_le.mpr hb') hδ.le).trans h4⟩
  refine ⟨(fun t => B (δ*t,y,δ*a,δ*b)),(fun t => δ • D (δ*t,y,δ*a,δ*b)),
    ((continuous_const (y := δ)).smul (hd'.comp (f := fun t => (δ*t,y,δ*a,δ*b))
      (by fun_prop))).continuousOn,?_,?_⟩
  · intro t ht
    have hp := (he (hbound t ht)).1.2
    have hb₀ := hp.2 hne
    refine ⟨hb₀.1,hb₀.2,?_,?_⟩
    · have ht' : HasDerivAt (fun s => δ*s) δ t := by
        simpa using (hasDerivAt_id' t).const_mul δ
      exact (hdb _ y (δ*a) (δ*b) hne).scomp t ht'
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      exact (mul_le_of_le_one_left (norm_nonneg _) (le_min_iff.mp hδ').1).trans hp.1
  · intro t ht
    have h' := he (hbound t (Icc_subset_Icc (by norm_num) (by norm_num) ht))
    exact scaled_generator h'.2 h'.1.1 w

theorem BodyLaw.axis (h : BodyLaw hd U P Q) (hP : P.PosDef) :
    ∃ r R L : ℝ, 0 < r ∧ 0 ≤ R ∧ 0 ≤ L ∧
      ∀ (δ y N : ℝ) (v : PhysicalH d), 0 < δ → δ ≤ r → |y| ≤ 2*δ →
      0 < N → ‖v‖ ≤ 1 → Band N v → axisShift hd U v δ y N R L :=
  h.generator.axis hP

#print axioms BodyLaw.axis
end Flandrin.Graph
