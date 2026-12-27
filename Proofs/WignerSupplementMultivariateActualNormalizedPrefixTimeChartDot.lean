module
public import WignerSupplementMultivariateActualTaylorPolynomialNormalizationDot
public import WignerSupplementMultivariateActualLinePureAnalyticWordsDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped BigOperators Topology ContDiff Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual normalized prefix chart with every original degree n≤level,
including any originally absent degrees. The coefficient is identically
one at true time zero for EVERY parameter (including outside the local
collar); it is jointly analytic near every point of the given closed
collar, and the identity there uses exactly original ordinary coefficients. -/
structure PaperMultiNormalizedPrefixTimeChartDot (F : X→ℝ→E) (p : X) where
  level : ℕ
  coeff : (Finset.range (level+1))→(X×ℝ)→ℝ
  radius : ℝ
  positive : 0<radius
  normalized : ∀ j u,coeff j (u,0)=1
  analyticNeighborhood : ∀ j,AnalyticOnNhd ℝ (coeff j) (Metric.closedBall (p,0) radius)
  identity : ∀ (u : X) (t : ℝ),u∈Metric.closedBall p radius →
    t∈Metric.closedBall 0 radius →
    F u t=∑ j : (Finset.range (level+1)),coeff j (u,t) •
      (t^j.1 • ordinaryTaylorCoeffDot (F u) j.1)

/-- Normalize a genuine finite original time expansion into a genuine
full finite degree prefix. Aggregate repeated original labels a_j,
subtract the actual Taylor polynomial of a_j through N-j, and add 1.
The finite truncated polynomial part equals the ORIGINAL Taylor
polynomial by actual ordinary-derivative uniqueness and the exact
finite monomial shift, so this preserves the entire original function.
No analytic division, rank assumption or additional neighborhood:
the original closed collar of this finite chart is retained. -/
theorem paperMultiLocalTimeExpansion_normalized_prefix_dot [FiniteDimensional ℝ X]
    (F : X→ℝ→E) (p : X) (D : PaperMultiLocalTimeExpansionDot F p) :
    ∃ C : PaperMultiNormalizedPrefixTimeChartDot F p,C.radius=D.radius := by
  classical
  let N := (D.terms.map Prod.snd).toFinset.sup id
  let T := Finset.range (N+1)
  let A (j : ℕ) (q : X×ℝ) := paperMultiIndexedAnalyticCoeffDot D.terms j q
  let b (j : T) (q : X×ℝ) : ℝ :=
    1+A j.1 q-paperMultiOrdinaryTaylorPolynomialDot (N-j.1) (fun t => A j.1 (q.1,t)) q.2
  have hTerm (a : ((X×ℝ)→ℝ)×ℕ) (ha : a∈D.terms) : a.2∈T := by
    have h := Finset.le_sup (f:=id)
      (show a.2∈(D.terms.map Prod.snd).toFinset from List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hA (j : ℕ) (q : X×ℝ) (hq : q∈Metric.closedBall (p,(0:ℝ)) D.radius) :
      AnalyticAt ℝ (A j) q :=
    paperMultiIndexedAnalyticCoeff_analyticAt_dot D.terms j q
      (fun a ha => D.coefficientAnalytic a ha q hq)
  have hAtZero (u : X) (hu : u∈Metric.closedBall p D.radius) :
      (u,(0:ℝ))∈Metric.closedBall (p,(0:ℝ)) D.radius := by
    change dist (u,(0:ℝ)) (p,(0:ℝ))≤D.radius
    rw [Prod.dist_eq,dist_self]
    exact max_le (show dist u p≤D.radius from hu) D.positive.le
  have hActual (u : X) (t : ℝ) (hu : u∈Metric.closedBall p D.radius)
      (ht : t∈Metric.closedBall (0:ℝ) D.radius) :
      F u t=∑ j : T,A j.1 (u,t) • (t^j.1 • ordinaryTaylorCoeffDot (F u) j.1) := by
    rw [D.exactExpansion u t hu ht]
    exact paperMultiIndexedAnalyticCoeff_aggregate_dot T D.terms
      (fun j q => q.2^j • ordinaryTaylorCoeffDot (F q.1) j) (u,t) hTerm
  have hNormalized (j : T) (u : X) : b j (u,0)=1 := by
    change 1+A j.1 (u,0)-paperMultiOrdinaryTaylorPolynomialDot (N-j.1)
      (fun t => A j.1 (u,t)) 0=1
    rw [paperMultiOrdinaryTaylorPolynomial_zero_dot]
    ring
  have hB (j : T) : AnalyticOnNhd ℝ (b j) (Metric.closedBall (p,0) D.radius) := by
    intro q hq
    have hqu : q.1∈Metric.closedBall p D.radius := by
      have hq' : dist q (p,(0:ℝ))≤D.radius := hq
      rw [Prod.dist_eq] at hq'
      exact (le_max_left _ _).trans hq'
    have hU : AnalyticAt ℝ (fun z : X×ℝ => z.1) q := (ContinuousLinearMap.fst ℝ X ℝ).analyticAt q
    have hT : AnalyticAt ℝ (fun z : X×ℝ => z.2) q := (ContinuousLinearMap.snd ℝ X ℝ).analyticAt q
    have hCoeff (k : ℕ) : AnalyticAt ℝ (fun u => ordinaryTaylorCoeffDot (fun t => A j.1 (u,t)) k) q.1 :=
      paperMultiActualParameterizedTimeCoeff_analyticAt_dot
        (fun u t => A j.1 (u,t)) q.1 (hA j.1 (q.1,0) (hAtZero q.1 hqu)) k
    have hPoly : AnalyticAt ℝ (fun z : X×ℝ =>
        paperMultiOrdinaryTaylorPolynomialDot (N-j.1) (fun t => A j.1 (z.1,t)) z.2) q := by
      unfold paperMultiOrdinaryTaylorPolynomialDot
      exact Finset.analyticAt_fun_sum (Finset.range (N-j.1+1))
        (fun k _ => (hT.pow k).smul ((hCoeff k).comp hU))
    have hOne : AnalyticAt ℝ (fun _ : X×ℝ => (1:ℝ)) q := analyticAt_const
    exact (hOne.add (hA j.1 q hq)).sub hPoly
  refine ⟨⟨N,b,D.radius,D.positive,hNormalized,hB,?_⟩,rfl⟩
  intro u t hu ht
  let c (n : ℕ) := ordinaryTaylorCoeffDot (F u) n
  let G (z : ℝ) := ∑ j : T,A j.1 (u,z) • (z^j.1 • c j.1)
  have hG : F u=ᶠ[𝓝 0]G := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) D.positive] with z hz
    exact hActual u z hu (Metric.ball_subset_closedBall hz)
  have hLine (k : ℕ) : AnalyticAt ℝ (fun z : ℝ => A k (u,z)) 0 :=
    (hA k (u,0) (hAtZero u hu)).comp
      ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => u) 0).prod analyticAt_id)
  have hSmooth (j : T) :
      ContDiffAt ℝ ∞ (fun z : ℝ => A j.1 (u,z) • (z^j.1 • c j.1)) 0 :=
    (hLine j.1).contDiffAt.smul ((analyticAt_id.pow j.1).contDiffAt.smul_const (c j.1))
  have hPoly : (∑ j : T,t^j.1 • c j.1)=
      ∑ j : T,paperMultiOrdinaryTaylorPolynomialDot (N-j.1) (fun z => A j.1 (u,z)) t • (t^j.1 • c j.1) := by
    calc
      _ = paperMultiOrdinaryTaylorPolynomialDot N (F u) t := by
        unfold paperMultiOrdinaryTaylorPolynomialDot
        exact Finset.sum_coe_sort T (fun n => t^n • c n)
      _ = paperMultiOrdinaryTaylorPolynomialDot N G t :=
        paperMultiOrdinaryTaylorPolynomial_congr_dot hG N t
      _ = ∑ j : T,paperMultiOrdinaryTaylorPolynomialDot N
          (fun z => A j.1 (u,z) • (z^j.1 • c j.1)) t :=
        paperMultiOrdinaryTaylorPolynomial_finset_sum_dot Finset.univ
          (fun j : T => fun z => A j.1 (u,z) • (z^j.1 • c j.1))
          (fun j _ => hSmooth j) N t
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact paperMultiOrdinaryTaylorPolynomial_weighted_const_dot
          (fun z => A j.1 (u,z)) (hLine j.1).contDiffAt (c j.1) N j.1
          (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)) t
  change F u t=∑ j : T,b j (u,t) • (t^j.1 • c j.1)
  rw [hActual u t hu ht]
  simp only [b,sub_smul,add_smul,one_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← hPoly]
  abel

#print axioms paperMultiLocalTimeExpansion_normalized_prefix_dot

end Wigner.SupplementPV.AnalyticGerms
