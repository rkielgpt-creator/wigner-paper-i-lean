module
public import WignerSupplementMultivariateActualCompactParameterExpansionDot
public import WignerSupplementCompactAnalyticDirectionalCoeffGeomDot

@[expose] public section

noncomputable section
namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot Wigner.Supplement51.Parametric
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def paperMultiActualTimeDirectionDot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ℝ →L[ℝ] (X×ℝ) :=
  (0 : ℝ →L[ℝ] X).prod (ContinuousLinearMap.id ℝ ℝ)

theorem paperMultiActualTimeDirection_norm_le_dot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ‖paperMultiActualTimeDirectionDot X‖≤1 := by
  rw [paperMultiActualTimeDirectionDot,ContinuousLinearMap.opNorm_prod]
  simp

/-- Uniform geometric true ordinary time coefficient bound for ANY
finite collection of finite lists of actual analytic scalar functions on
compact parameter/time sets. Reuses the separately established compact
analytic change-origin bound; does not reconstruct it. A single pair of
constants is selected before all time derivative orders and points. -/
theorem paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot {A I : Type*}
    (C : Finset A) (S : A→Set (X×ℝ))
    (L : A→List (((X×ℝ)→ℝ)×I))
    (hS : ∀ p∈C,IsCompact (S p))
    (hA : ∀ p∈C,∀ a∈L p,AnalyticOnNhd ℝ a.1 (S p)) :
    ∃ M K : ℝ,0≤M ∧ 1≤K ∧
      ∀ p∈C,∀ a∈L p,∀ q∈S p,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (fun t : ℝ => a.1 (q.1,q.2+t)) n‖≤M*K^n := by
  classical
  let J := Σ p : C,(L p.1).toFinset
  have hLocal (j : J) :
      ∃ M K : ℝ,0≤M ∧ 1≤K ∧ ∀ q∈S j.1.1,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot
          (fun t : ℝ => j.2.1.1 (q+paperMultiActualTimeDirectionDot X t)) n‖≤M*K^n :=
    oneParamAnalyticDirectionalCoeff_compact_geometric_dot j.2.1.1 (S j.1.1)
      (hS j.1.1 j.1.2)
      (hA j.1.1 j.1.2 j.2.1 (List.mem_toFinset.mp j.2.2))
      (paperMultiActualTimeDirectionDot X) (paperMultiActualTimeDirection_norm_le_dot X)
  choose M K hM hK hBd using hLocal
  let M₀ := ∑ j : J,M j
  let K₀ := 1+∑ j : J,K j
  have hM₀ : 0≤M₀ := Finset.sum_nonneg (fun j _ => hM j)
  have hKsum : 0≤∑ j : J,K j := Finset.sum_nonneg (fun j _ => zero_le_one.trans (hK j))
  have hK₀ : 1≤K₀ := by dsimp [K₀]; linarith
  refine ⟨M₀,K₀,hM₀,hK₀,?_⟩
  intro p hp a ha q hq n
  let j : J := ⟨⟨p,hp⟩,⟨a,List.mem_toFinset.mpr ha⟩⟩
  have hMj : M j≤M₀ := Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ j)
  have hKj : K j≤K₀ := by
    have h := Finset.single_le_sum (fun k _ => zero_le_one.trans (hK k)) (Finset.mem_univ j)
    dsimp [K₀]
    linarith
  have h := hBd j q hq n
  change ‖ordinaryTaylorCoeffDot (fun t : ℝ => a.1 (q+paperMultiActualTimeDirectionDot X t)) n‖≤
    M j*K j^n at h
  have he : (fun t : ℝ => a.1 (q+paperMultiActualTimeDirectionDot X t))=
      fun t => a.1 (q.1,q.2+t) := by
    funext t
    change a.1 (q.1+0,q.2+t)=_
    rw [add_zero]
  rw [he] at h
  exact h.trans (mul_le_mul hMj (pow_le_pow_left₀ (zero_le_one.trans (hK j)) hKj _)
    (pow_nonneg (zero_le_one.trans (hK j)) _) hM₀)

/-- The finite actual compact parameter expansion from the preceding
theorem has common geometric time coefficient bounds on all its
chosen closed boxes, including every finite actual coefficient function.
The bound is independent of the selected chart, current parameter,
derivative order (apart from K^n), and actual time center. -/
theorem paperMultiCompactParameter_finite_local_expansions_geometric_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (K₀ : Set X) (hK₀ : IsCompact K₀) (F : X→ℝ→E)
    (hF : ∀ p∈K₀,AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    ∃ (C : Finset K₀) (D : ∀ p : K₀,PaperMultiLocalTimeExpansionDot F p.1) (r M K : ℝ),
      0<r ∧ 0≤M ∧ 1≤K ∧ (∀ p∈C,r≤(D p).radius) ∧
      (∀ p∈C,∀ a∈(D p).terms,∀ q∈Metric.closedBall (p.1,(0:ℝ)) (D p).radius,
        ∀ n : ℕ,‖ordinaryTaylorCoeffDot (fun t : ℝ => a.1 (q.1,q.2+t)) n‖≤M*K^n) ∧
      ∀ u∈K₀,∃ p∈C,u∈Metric.ball p.1 (D p).radius ∧
        ∀ t : ℝ,‖t‖≤r →
          F u t=((D p).terms.map
            (fun a => a.1 (u,t) • (t^a.2 • ordinaryTaylorCoeffDot (F u) a.2))).sum := by
  obtain ⟨C,D,r,hr,hR,hComp,hOut⟩ := paperMultiCompactParameter_finite_local_expansions_dot K₀ hK₀ F hF
  obtain ⟨M,K,hM,hK,hBound⟩ := paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot
    C (fun p => Metric.closedBall (p.1,(0:ℝ)) (D p).radius) (fun p => (D p).terms)
    hComp (fun p _ a ha => (D p).coefficientAnalytic a ha)
  exact ⟨C,D,r,M,K,hr,hM,hK,hR,hBound,hOut⟩

#check paperMultiActualTimeDirection_norm_le_dot
#print axioms paperMultiActualTimeDirection_norm_le_dot
#check paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot
#print axioms paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot
#check paperMultiCompactParameter_finite_local_expansions_geometric_dot
#print axioms paperMultiCompactParameter_finite_local_expansions_geometric_dot

end Wigner.SupplementPV.AnalyticGerms
