module
public import WignerPaperISteinStreetOrbitPolynomialCertificateDot
public import WignerPaperISteinStreetQuantitativeNearBasisRankDot
public import WignerPaperISteinStreetFiniteOperatorOrbitDot
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix BigOperators
open WignerPaperISteinStreet

namespace Wigner.SupplementPV.AnalyticWordControlDot

abbrev SampledOrbitDataDot (d : ℕ) (S T : Type*) :=
  (S → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (T → Fin d → ℝ)

abbrev SampledOrbitColumnIndexDot (d : ℕ) (S T : Type*) :=
  (Σ k : Fin (d+1), Fin k.val → S) × T

def sampledOpEstimateDot {d : ℕ} {I S : Type*} [Fintype S]
    (W : I → S → ℝ) (a : S → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    I → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  fun i => ∑ s : S, W i s • a s

def sampledVectorEstimateDot {d : ℕ} {J T : Type*} [Fintype T]
    (W : J → T → ℝ) (v : T → Fin d → ℝ) : J → Fin d → ℝ :=
  fun j => ∑ t : T, W j t • v t

def sampledEstimatedDataDot {d : ℕ} {I J S T : Type*} [Fintype S] [Fintype T]
    (WA : I → S → ℝ) (WV : J → T → ℝ) (p : SampledOrbitDataDot d S T) :
    ((I → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (J → Fin d → ℝ)) :=
  (sampledOpEstimateDot WA p.1,sampledVectorEstimateDot WV p.2)

theorem sampled_estimated_data_continuous_dot {d : ℕ} {I J S T : Type*} [Fintype S] [Fintype T]
    (WA : I → S → ℝ) (WV : J → T → ℝ) :
    Continuous (sampledEstimatedDataDot (d:=d) WA WV) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun p : SampledOrbitDataDot d S T => ∑ s : S, WA i s • p.1 s)
    exact continuous_finsetSum Finset.univ (fun s _ => by
      have hc : Continuous (fun _ : SampledOrbitDataDot d S T => WA i s) := continuous_const
      simpa only [Pi.smul_def', Function.comp_apply] using hc.smul ((continuous_apply s).comp continuous_fst))
  · apply continuous_pi
    intro j
    change Continuous (fun p : SampledOrbitDataDot d S T => ∑ t : T, WV j t • p.2 t)
    exact continuous_finsetSum Finset.univ (fun t _ => by
      have hc : Continuous (fun _ : SampledOrbitDataDot d S T => WV j t) := continuous_const
      simpa only [Pi.smul_def', Function.comp_apply] using hc.smul ((continuous_apply t).comp continuous_snd))

theorem sampled_estimated_data_invariant_dot {d : ℕ} {I J S T : Type*}
    [Fintype S] [Fintype T] (WA : I → S → ℝ) (WV : J → T → ℝ)
    (p : SampledOrbitDataDot d S T) (H : Submodule ℝ (Fin d → ℝ))
    (hA : ∀ s x, x ∈ H → p.1 s x ∈ H) (hV : ∀ t, p.2 t ∈ H) :
    (∀ i x, x ∈ H → (sampledEstimatedDataDot WA WV p).1 i x ∈ H) ∧
      (∀ j, (sampledEstimatedDataDot WA WV p).2 j ∈ H) := by
  constructor
  · intro i x hx
    change (∑ s : S, WA i s • p.1 s) x ∈ H
    have h : (∑ s : S, WA i s • p.1 s) x = ∑ s : S, (WA i s • p.1 s) x :=
      map_sum (ContinuousLinearMap.apply ℝ (Fin d → ℝ) x)
        (fun s : S => WA i s • p.1 s) Finset.univ
    rw [h]
    exact H.sum_mem (fun s _ => H.smul_mem _ (hA s x hx))
  · intro j
    change (∑ t : T, WV j t • p.2 t) ∈ H
    exact H.sum_mem (fun t _ => H.smul_mem _ (hV t))

/-- The actual finite sample matrices and vectors have a full orbit span
as soon as their polynomial coefficient approximants are close to a
coordinate basis. Depth at most the genuine generated dimension is
enough, by the already proved stabilization theorem. -/
theorem sampled_polynomial_orbit_span_eq_top_dot {d : ℕ} {I J S T : Type*}
    [Fintype S] [Fintype T] (WA : I → S → ℝ) (WV : J → T → ℝ)
    (p : SampledOrbitDataDot d S T)
    (P : Fin d → OrbitVectorPolynomialDot I J (Fin d → ℝ))
    {e : ℝ} (he : 0 ≤ e) (hSmall : (d:ℝ)*e < 1)
    (hClose : ∀ j, ‖(P j).eval (sampledEstimatedDataDot WA WV p) -
      (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    linearOrbitWordSpanDot (Set.range fun s => (p.1 s).toLinearMap)
        (Set.range p.2) d = ⊤ := by
  let A : Set (Module.End ℝ (Fin d → ℝ)) := Set.range fun s => (p.1 s).toLinearMap
  let V := Set.range p.2
  let H := linearOrbitWordSpanDot A V d
  have hDim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  obtain ⟨hV,hA⟩ := linear_orbit_word_span_finrank_invariant_dot A V
  rw [hDim] at hV hA
  have hA' : ∀ s x, x ∈ H → p.1 s x ∈ H :=
    fun s x hx => hA (p.1 s).toLinearMap ⟨s,rfl⟩ x hx
  have hV' : ∀ t, p.2 t ∈ H := fun t => hV ⟨t,rfl⟩
  obtain ⟨hEA,hEV⟩ := sampled_estimated_data_invariant_dot WA WV p H hA' hV'
  have hMem : ∀ j, (P j).eval (sampledEstimatedDataDot WA WV p) ∈ H := by
    intro j
    exact (P j).mem_of_invariant (sampledEstimatedDataDot WA WV p).1
      (sampledEstimatedDataDot WA WV p).2 H hEA hEV
  exact near_coordinate_basis_submodule_eq_top_dot H
    (fun j => (P j).eval (sampledEstimatedDataDot WA WV p)) hMem he hSmall hClose

theorem sampled_list_range_lift_dot {S E : Type*} (a : S → E) (w : List E)
    (h : ∀ x ∈ w, x ∈ Set.range a) :
    ∃ ws : List S, ws.length = w.length ∧ ws.map a = w := by
  revert h
  induction w with
  | nil =>
    intro _
    exact ⟨[],rfl,rfl⟩
  | cons x w ih =>
    intro h
    obtain ⟨s,hs⟩ := h x (by simp)
    obtain ⟨ws,hLen,hMap⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨s::ws,?_,?_⟩
    · simp only [List.length_cons,hLen]
    · simp only [List.map_cons,hs,hMap]

def sampledOrbitColumnDot {d : ℕ} {S T : Type*}
    (p : SampledOrbitDataDot d S T) (j : SampledOrbitColumnIndexDot d S T) : Fin d → ℝ :=
  linearOrbitApplyDot ((List.ofFn j.1.2).map fun s => (p.1 s).toLinearMap) (p.2 j.2)

theorem sampled_orbit_word_set_is_finite_columns_dot {d : ℕ} {S T : Type*}
    (p : SampledOrbitDataDot d S T) :
    linearOrbitWordSetDot (Set.range fun s => (p.1 s).toLinearMap) (Set.range p.2) d =
      Set.range (sampledOrbitColumnDot p) := by
  ext z
  constructor
  · rintro ⟨w,hw,hwa,x,⟨t,rfl⟩,heq⟩
    obtain ⟨ws,hLen,hMap⟩ := sampled_list_range_lift_dot (fun s => (p.1 s).toLinearMap) w hwa
    have hd : ws.length ≤ d := by rw [hLen]; exact hw
    let k : Fin (d+1) := ⟨ws.length,Nat.lt_succ_of_le hd⟩
    let j : SampledOrbitColumnIndexDot d S T := (⟨k,fun i => ws[i.val]⟩,t)
    refine ⟨j,?_⟩
    change linearOrbitApplyDot ((List.ofFn (fun i : Fin ws.length => ws[i.val])).map
      (fun s => (p.1 s).toLinearMap)) (p.2 t) = z
    rw [List.ofFn_getElem,hMap]
    exact heq
  · rintro ⟨j,rfl⟩
    refine ⟨(List.ofFn j.1.2).map (fun s => (p.1 s).toLinearMap),?_,?_,
      p.2 j.2,⟨j.2,rfl⟩,rfl⟩
    · rw [List.length_map,List.length_ofFn]
      exact Nat.le_of_lt_succ j.1.1.isLt
    · intro f hf
      obtain ⟨s,_,hs⟩ := List.mem_map.mp hf
      exact ⟨s,hs⟩

theorem sampled_orbit_word_eval_continuous_dot {d : ℕ} {S T : Type*}
    (w : List S) (t : T) :
    Continuous (fun p : SampledOrbitDataDot d S T =>
      linearOrbitApplyDot (w.map fun s => (p.1 s).toLinearMap) (p.2 t)) := by
  induction w with
  | nil =>
    exact (continuous_apply t).comp continuous_snd
  | cons s w ih =>
    change Continuous (fun p : SampledOrbitDataDot d S T =>
      p.1 s (linearOrbitApplyDot (w.map fun r => (p.1 r).toLinearMap) (p.2 t)))
    exact ((continuous_apply s).comp continuous_fst).clm_apply ih

theorem sampled_orbit_column_continuous_dot {d : ℕ} {S T : Type*}
    (j : SampledOrbitColumnIndexDot d S T) :
    Continuous (fun p : SampledOrbitDataDot d S T => sampledOrbitColumnDot p j) :=
  sampled_orbit_word_eval_continuous_dot (List.ofFn j.1.2) j.2

def sampledOrbitMatrixDot {d : ℕ} {S T : Type*} (p : SampledOrbitDataDot d S T) :
    Matrix (Fin d) (SampledOrbitColumnIndexDot d S T) ℝ :=
  Matrix.of (fun i j => sampledOrbitColumnDot p j i)

theorem sampled_orbit_matrix_continuous_dot {d : ℕ} {S T : Type*} :
    Continuous (sampledOrbitMatrixDot (d:=d) (S:=S) (T:=T)) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp (sampled_orbit_column_continuous_dot j)

theorem coordinate_matrix_row_injective_of_span_dot {d : ℕ} {L : Type*} [Fintype L]
    (cols : L → Fin d → ℝ) (hSpan : Submodule.span ℝ (Set.range cols) = ⊤) :
    Function.Injective (Matrix.of (fun i j => cols j i)).vecMul := by
  classical
  let M : Matrix (Fin d) L ℝ := Matrix.of (fun i j => cols j i)
  intro x y hxy
  change x ᵥ* M = y ᵥ* M at hxy
  have hzero : (x-y) ᵥ* M = 0 := by
    rw [Matrix.sub_vecMul,hxy,sub_self]
  let A : (Fin d → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (x-y)
  have hA : Submodule.span ℝ (Set.range cols) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (x-y) ⬝ᵥ cols j = 0
    exact congrFun hzero j
  rw [hSpan] at hA
  funext i
  have h : A (Pi.single i (1:ℝ) : Fin d → ℝ) = 0 :=
    LinearMap.mem_ker.mp (hA (Submodule.mem_top : (Pi.single i (1:ℝ) : Fin d → ℝ) ∈ (⊤ : Submodule ℝ (Fin d → ℝ))))
  change (x-y) ⬝ᵥ (Pi.single i (1:ℝ) : Fin d → ℝ) = 0 at h
  rw [dotProduct_single_one] at h
  exact sub_eq_zero.mp h

/-- The true Gram of all literal finite sampled orbit columns. No
selection of a parameter-dependent minor is needed. -/
def sampledOrbitGramDetDot {d : ℕ} {S T : Type*} [Fintype S] [Fintype T]
    (p : SampledOrbitDataDot d S T) : ℝ :=
  (sampledOrbitMatrixDot p * (sampledOrbitMatrixDot p)ᴴ).det

theorem sampled_orbit_gram_continuous_dot {d : ℕ} {S T : Type*} [Fintype S] [Fintype T] :
    Continuous (sampledOrbitGramDetDot (d:=d) (S:=S) (T:=T)) :=
  (sampled_orbit_matrix_continuous_dot.matrix_mul
    sampled_orbit_matrix_continuous_dot.matrix_conjTranspose).matrix_det

theorem sampled_polynomial_gram_pos_dot {d : ℕ} {I J S T : Type*}
    [Fintype S] [Fintype T] (WA : I → S → ℝ) (WV : J → T → ℝ)
    (p : SampledOrbitDataDot d S T)
    (P : Fin d → OrbitVectorPolynomialDot I J (Fin d → ℝ))
    {e : ℝ} (he : 0 ≤ e) (hSmall : (d:ℝ)*e < 1)
    (hClose : ∀ j, ‖(P j).eval (sampledEstimatedDataDot WA WV p) -
      (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    0 < sampledOrbitGramDetDot p := by
  have hSpan := sampled_polynomial_orbit_span_eq_top_dot WA WV p P he hSmall hClose
  change Submodule.span ℝ
    (linearOrbitWordSetDot (Set.range fun s => (p.1 s).toLinearMap) (Set.range p.2) d) = ⊤ at hSpan
  rw [sampled_orbit_word_set_is_finite_columns_dot p] at hSpan
  exact (Matrix.PosDef.mul_conjTranspose_self (sampledOrbitMatrixDot p)
    (coordinate_matrix_row_injective_of_span_dot (sampledOrbitColumnDot p) hSpan)).det_pos

/-- Uniform quantitative rank on any bounded family of the actual
finite sample arrays. The closure used here is only a finite-dimensional
array space with continuous polynomial constraints; its points need not
be curves, groups, or normalized limits of groups. -/
theorem bounded_sampled_polynomial_gram_uniform_dot {d : ℕ} {I J S T : Type*}
    [Fintype S] [Fintype T] (WA : I → S → ℝ) (WV : J → T → ℝ)
    (P : Fin d → OrbitVectorPolynomialDot I J (Fin d → ℝ))
    (K : Set (SampledOrbitDataDot d S T)) (R : ℝ)
    (hBound : ∀ p ∈ K, ‖p‖ ≤ R)
    {e : ℝ} (he : 0 ≤ e) (hSmall : (d:ℝ)*e < 1)
    (hClose : ∀ p ∈ K, ∀ j, ‖(P j).eval (sampledEstimatedDataDot WA WV p) -
      (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ sampledOrbitGramDetDot p := by
  let G : Set (SampledOrbitDataDot d S T) := {p | ∀ j, ‖(P j).eval
    (sampledEstimatedDataDot WA WV p) - (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e}
  have hG : IsClosed G := by
    have hEq : G = ⋂ j : Fin d, {p : SampledOrbitDataDot d S T |
        ‖(P j).eval (sampledEstimatedDataDot WA WV p) -
          (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e} := by
      ext p
      simp [G]
    rw [hEq]
    apply isClosed_iInter
    intro j
    exact isClosed_le (((P j).continuous_eval.comp
      (sampled_estimated_data_continuous_dot WA WV)).sub continuous_const).norm continuous_const
  let L := Metric.closedBall (0 : SampledOrbitDataDot d S T) R ∩ G
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right hG
  have hKL : K ⊆ L := by
    intro p hp
    refine ⟨?_,hClose p hp⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hBound p hp
  have hPos : ∀ p ∈ L, 0 < sampledOrbitGramDetDot p :=
    fun p hp => sampled_polynomial_gram_pos_dot WA WV p P he hSmall hp.2
  obtain ⟨c,hc,hLower⟩ := hL.exists_forall_le'
    sampled_orbit_gram_continuous_dot.continuousOn hPos
  exact ⟨c,hc,fun p hp => hLower p (hKL hp)⟩

#print axioms sampled_estimated_data_continuous_dot
#print axioms sampled_estimated_data_invariant_dot
#print axioms sampled_polynomial_orbit_span_eq_top_dot
#print axioms sampled_list_range_lift_dot
#print axioms sampled_orbit_word_set_is_finite_columns_dot
#print axioms sampled_orbit_word_eval_continuous_dot
#print axioms sampled_orbit_column_continuous_dot
#print axioms sampled_orbit_matrix_continuous_dot
#print axioms coordinate_matrix_row_injective_of_span_dot
#print axioms sampled_orbit_gram_continuous_dot
#print axioms sampled_polynomial_gram_pos_dot
#print axioms bounded_sampled_polynomial_gram_uniform_dot

end Wigner.SupplementPV.AnalyticWordControlDot
