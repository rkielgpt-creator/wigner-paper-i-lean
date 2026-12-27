module
public import WignerSupplementOneParameterCoefficientModuleDot
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology BigOperators ContDiff

/-- Actual finite analytic structure coefficients for selected original
vectors. Local generation at each original index is a germ statement;
only the finitely many selected pairs acquire a common closed collar. -/
structure OneParamBracketTableDot {I : Type*} {m : ℕ}
    (p : ℝ) (v : I → ℝ → Fin m → ℝ) (d : I → ℕ) (join : I → I → I) where
  indices : Finset I
  local_generates : ∀ i : I, ∃ T : Finset I,
    (∀ j ∈ T, j ∈ indices ∧ d j ≤ d i) ∧
    ∃ c : T → ℝ → ℝ, (∀ j, AnalyticAt ℝ (c j) p) ∧
      ∀ᶠ x in 𝓝 p, ∀ a : Fin m, (∑ j : T, c j x * v j.1 x a) = v i x a
  coeff : indices → indices → indices → ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  vector_analytic : ∀ i : indices, ∀ a : Fin m, ∀ x ∈ Metric.closedBall p radius,
    AnalyticAt ℝ (fun y => v i.1 y a) x
  coeff_analytic : ∀ i j k : indices, ∀ x ∈ Metric.closedBall p radius,
    AnalyticAt ℝ (coeff i j k) x
  zero_above : ∀ i j k : indices, d i.1+d j.1 < d k.1 → coeff i j k = 0
  identity : ∀ i j : indices, ∀ x ∈ Metric.closedBall p radius, ∀ a : Fin m,
    (∑ k : indices, coeff i j k x * v k.1 x a) = v (join i.1 j.1) x a

/-- Apply the degree-filtered analytic germ module to the finitely many
selected pairs only. The chosen coefficients, their analytic domain and
all the finite identities are simultaneous on one actual neighborhood,
without a constant-rank assumption. -/
theorem oneParamBracketTable_exists_dot {I : Type*} {m : ℕ}
    (p : ℝ) (v : I → ℝ → Fin m → ℝ) (d : I → ℕ) (join : I → I → I)
    (hv : ∀ i a, AnalyticAt ℝ (fun x => v i x a) p)
    (hdegree : ∀ i j, d (join i j) ≤ d i+d j) :
    Nonempty (OneParamBracketTableDot p v d join) := by
  classical
  obtain ⟨S,hS⟩ := oneParameterCoefficient_local_decomposition_dot p v d hv
  have hPair (i j : S) : ∃ b : S → ℝ → ℝ,
      (∀ k, AnalyticAt ℝ (b k) p) ∧
      (∀ k : S, d i.1+d j.1 < d k.1 → b k = 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ a : Fin m,
        (∑ k : S, b k x * v k.1 x a) = v (join i.1 j.1) x a := by
    obtain ⟨T,hT,c,hc,heq⟩ := hS (join i.1 j.1)
    let b (k : I) (x : ℝ) : ℝ := if h : k ∈ T then c ⟨k,h⟩ x else 0
    have hTS : T ⊆ S := fun k hk => (hT k hk).1
    have hbIn (k : I) (hk : k ∈ T) : b k = c ⟨k,hk⟩ := by
      funext x
      simp [b,hk]
    have hbOut (k : I) (hk : k ∉ T) : b k = 0 := by
      funext x
      simp [b,hk]
    refine ⟨fun k => b k.1,?_,?_,?_⟩
    · intro k
      change AnalyticAt ℝ (b k.1) p
      by_cases hk : k.1 ∈ T
      · rw [hbIn k.1 hk]
        exact hc ⟨k.1,hk⟩
      · rw [hbOut k.1 hk]
        exact analyticAt_const
    · intro k hk
      apply hbOut
      intro hmem
      have hle : d k.1 ≤ d i.1+d j.1 := ((hT k.1 hmem).2).trans (hdegree i.1 j.1)
      exact (not_le_of_gt hk) hle
    · filter_upwards [heq] with x hx
      intro a
      calc
        (∑ k : S, b k.1 x * v k.1 x a) = ∑ k ∈ S, b k x * v k x a :=
          Finset.sum_coe_sort S (fun k => b k x * v k x a)
        _ = ∑ k ∈ T, b k x * v k x a := by
          symm
          apply Finset.sum_subset hTS
          intro k _ hk
          rw [hbOut k hk]
          simp
        _ = ∑ k : T, b k.1 x * v k.1 x a :=
          (Finset.sum_coe_sort T (fun k => b k x * v k x a)).symm
        _ = ∑ k : T, c k x * v k.1 x a := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hbIn k.1 k.2]
        _ = _ := hx a
  let c (i j : S) := (hPair i j).choose
  have hc (i j : S) :
      (∀ k, AnalyticAt ℝ (c i j k) p) ∧
      (∀ k : S, d i.1+d j.1 < d k.1 → c i j k = 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ a : Fin m,
        (∑ k : S, c i j k x * v k.1 x a) = v (join i.1 j.1) x a :=
    (hPair i j).choose_spec
  have hV : ∀ᶠ x in 𝓝 p, ∀ i : S, ∀ a : Fin m,
      AnalyticAt ℝ (fun y => v i.1 y a) x :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun a => (hv i.1 a).eventually_analyticAt))
  have hC : ∀ᶠ x in 𝓝 p, ∀ i j k : S, AnalyticAt ℝ (c i j k) x :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      Filter.eventually_all.mpr (fun k => ((hc i j).1 k).eventually_analyticAt)))
  have hEq : ∀ᶠ x in 𝓝 p, ∀ i j : S, ∀ a : Fin m,
      (∑ k : S, c i j k x * v k.1 x a) = v (join i.1 j.1) x a :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (hc i j).2.2))
  obtain ⟨r,hr,hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.and (hC.and hEq))
  refine ⟨⟨S,hS,c,r,hr,?_,?_,?_,?_⟩⟩
  · intro i a x hx
    exact (hBall hx).1 i a
  · intro i j k x hx
    exact (hBall hx).2.1 i j k
  · intro i j k h
    exact (hc i j).2.1 k h
  · intro i j x hx a
    exact (hBall hx).2.2 i j a

/-- The normalized table contains only nonnegative integer powers of the
one-axis scale. The zero-above-degree field handles truncated subtraction:
no reciprocal of the scale or of a parameter-dependent rank minor. -/
def oneParamBracketScaledCoeffDot {I : Type*} {m : ℕ} {p : ℝ}
    {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    (C : OneParamBracketTableDot p v d join) (δ : ℝ)
    (i j k : C.indices) (x : ℝ) : ℝ :=
  δ^(d i.1+d j.1-d k.1)*C.coeff i j k x

theorem oneParamBracket_scaled_identity_dot {I : Type*} {m : ℕ} {p : ℝ}
    {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    (C : OneParamBracketTableDot p v d join) (δ : ℝ)
    (i j : C.indices) {x : ℝ} (hx : x ∈ Metric.closedBall p C.radius) (a : Fin m) :
    δ^(d i.1+d j.1)*v (join i.1 j.1) x a =
      ∑ k : C.indices, oneParamBracketScaledCoeffDot C δ i j k x * (δ^(d k.1)*v k.1 x a) := by
  classical
  rw [← C.identity i j x hx a,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : d k.1 ≤ d i.1+d j.1
  · have hp : δ^(d i.1+d j.1-d k.1)*δ^(d k.1) = δ^(d i.1+d j.1) := by
      rw [← pow_add,Nat.sub_add_cancel hk]
    unfold oneParamBracketScaledCoeffDot
    calc
      _ = (δ^(d i.1+d j.1-d k.1)*δ^(d k.1))*(C.coeff i j k x*v k.1 x a) := by rw [hp]
      _ = _ := by ac_rfl
  · have hzero := C.zero_above i j k (lt_of_not_ge hk)
    simp [oneParamBracketScaledCoeffDot,hzero]

/-- For an actual bilinear bracket whose original indexed vectors include
the bracket, the same selected table is an exact bracket identity for
the scaled vectors, even at vanishing scale and parameter rank drops. -/
theorem oneParamBracket_actual_bilinear_scaled_dot {I : Type*} {m : ℕ} {p : ℝ}
    {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    (C : OneParamBracketTableDot p v d join)
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hB : ∀ i j x, B (v i x) (v j x) = v (join i j) x)
    (δ : ℝ) (i j : C.indices) {x : ℝ} (hx : x ∈ Metric.closedBall p C.radius) :
    B (δ^(d i.1) • v i.1 x) (δ^(d j.1) • v j.1 x) =
      ∑ k : C.indices, oneParamBracketScaledCoeffDot C δ i j k x • (δ^(d k.1) • v k.1 x) := by
  classical
  rw [B.map_smul,LinearMap.smul_apply,map_smul,smul_smul,← pow_add,hB]
  funext a
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    oneParamBracket_scaled_identity_dot C δ i j hx a

/-- Uniform bounds for every fixed ordinary parameter derivative order of
the normalized finite table, on the very same closed collar. The bound
is independent of the scale in [0,1]; no shrinking with derivative order. -/
theorem oneParamBracket_scaled_jets_dot {I : Type*} {m : ℕ} {p : ℝ}
    {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    (C : OneParamBracketTableDot p v d join) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ i j k : C.indices,
      ∀ x ∈ Metric.closedBall p C.radius,
        ‖iteratedFDeriv ℝ n (oneParamBracketScaledCoeffDot C δ i j k) x‖ ≤ M := by
  classical
  have hEach (t : C.indices × C.indices × C.indices) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall p C.radius,
        ‖iteratedFDeriv ℝ n (C.coeff t.1 t.2.1 t.2.2) x‖ ≤ M := by
    let h := fun x => ‖iteratedFDeriv ℝ n (C.coeff t.1 t.2.1 t.2.2) x‖
    have hCont : ContinuousOn h (Metric.closedBall p C.radius) := by
      intro x hx
      have hd : ContDiffAt ℝ ∞ (C.coeff t.1 t.2.1 t.2.2) x :=
        (C.coeff_analytic t.1 t.2.1 t.2.2 x hx).contDiffAt
      exact (hd.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_closedBall p C.radius).bddAbove_image hCont
    exact ⟨max 0 M,le_max_left _ _,fun x hx =>
      (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  let M (t : C.indices × C.indices × C.indices) := (hEach t).choose
  have hM (t : C.indices × C.indices × C.indices) :
      0 ≤ M t ∧ ∀ x ∈ Metric.closedBall p C.radius,
        ‖iteratedFDeriv ℝ n (C.coeff t.1 t.2.1 t.2.2) x‖ ≤ M t :=
    (hEach t).choose_spec
  refine ⟨∑ t, M t,Finset.sum_nonneg (fun t _ => (hM t).1),?_⟩
  intro δ hδ i j k x hx
  let s := δ^(d i.1+d j.1-d k.1)
  have hs0 : 0 ≤ s := pow_nonneg hδ.1 _
  have hs1 : s ≤ 1 := by
    dsimp [s]
    simpa only [one_pow] using pow_le_pow_left₀ hδ.1 hδ.2 (d i.1+d j.1-d k.1)
  have hd : ContDiffAt ℝ n (C.coeff i j k) x := (C.coeff_analytic i j k x hx).contDiffAt
  have hf : (oneParamBracketScaledCoeffDot C δ i j k) = (fun y => s • C.coeff i j k y) := rfl
  rw [hf,iteratedFDeriv_const_smul_apply' hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hs1).trans ((hM (i,j,k)).2 x hx)).trans
    (Finset.single_le_sum (fun t _ => (hM t).1) (Finset.mem_univ (i,j,k)))

#check OneParamBracketTableDot
#print axioms OneParamBracketTableDot
#check oneParamBracketTable_exists_dot
#print axioms oneParamBracketTable_exists_dot
#check oneParamBracketScaledCoeffDot
#print axioms oneParamBracketScaledCoeffDot
#check oneParamBracket_scaled_identity_dot
#print axioms oneParamBracket_scaled_identity_dot
#check oneParamBracket_actual_bilinear_scaled_dot
#print axioms oneParamBracket_actual_bilinear_scaled_dot
#check oneParamBracket_scaled_jets_dot
#print axioms oneParamBracket_scaled_jets_dot

end Wigner.Supplement51.Parametric
