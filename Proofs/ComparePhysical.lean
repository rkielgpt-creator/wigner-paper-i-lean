module
public import CompareCurve
public import ShiftCayleyAxis

@[expose] public section

/-! Physical graph estimate for the comparison error from the
single unshifted body derivative on real matrix lines. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d} {P Q : Mat d}

def physicalPair (P Q : Mat d) : LocalFamily d :=
  fun x y => physical (mix P Q x y)

def comparisonPair (P Q : Mat d) : LocalFamily d :=
  fun x y => physical (cayleyChart (comparisonC P Q x y))

def lieOperator (hd : 0 < d) : OperatorMap d where
  toFun X := Complex.I • symbol hd (lieQuadratic X)
  map_add' X Y := by
    simp only [lieQuadratic,Matrix.mul_add,smul_add,map_add]
  map_smul' a X := by
    simp only [lieQuadratic,Matrix.mul_smul,RingHom.id_apply]
    rw [smul_comm (1/2:ℝ) a,map_smul,smul_comm Complex.I a]

theorem LineBody.path (h : LineBody hd) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∃ W : ℝ → Lift d,
      W 0 = comparisonPair P Q p.1 p.2 ∧ W 1 = physicalPair P Q p.1 p.2 ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun s => W s (embed hd z))
        (W t (lieOperator hd (comparisonLog P Q p.1 p.2) z)) t := by
  filter_upwards [chartMotion_near hP hQ] with p he
  obtain ⟨h₀,h₁,hc⟩ := he
  refine ⟨fun t => physical (chartMotion P Q p.1 p.2 t),?_,?_,?_⟩
  · exact congrArg physical h₀
  · exact congrArg physical h₁
  · intro t ht z
    obtain ⟨hi,hs,D,hD,hX⟩ := hc t ht
    have hu := h.curve hD hs hi z
    rw [hX,←map_smul] at hu
    exact hu

theorem LineBody.comparison (h : LineBody hd) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ (N : ℝ) (v : PhysicalH d), 0 < N → ‖v‖ ≤ 1 → Band N v →
      ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        ‖physicalPair P Q x y v - comparisonPair P Q x y v‖ ≤
          C * N * |x| * |y| * (|x|+|y|) := by
  obtain ⟨R,K,hR,hK,hm,_⟩ := comparisonLog_data P Q
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (h.path hP hQ)
  let M := graphMapNorm (D := Mat d) (H := FockH d →L[ℝ] PhysicalH d) (lieOperator hd)
  have hM : 0 ≤ M := norm_nonneg _
  obtain ⟨hF⟩ := hm (min R r) (min_le_left _ _)
  refine ⟨min R r,2*M*K,lt_min hR hr,by positivity,?_⟩
  intro N v hN hv hb
  apply hF.band_difference hd hN hv hb (lieOperator hd) hM
    (fun X => graphMapBound (lieOperator hd) X le_rfl)
  intro x y hx hy
  apply he (x := (x,y))
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le hx hy).trans (min_le_right _ _)

#print axioms LineBody.path
#print axioms LineBody.comparison
end Flandrin.Graph
