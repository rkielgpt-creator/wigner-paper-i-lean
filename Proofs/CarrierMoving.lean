module
public import CarrierRows

@[expose] public section

/-!
# A moving maximal negative family

At each step a new vector is chosen once from the dense set. All
projection and normalization coefficients are continuous at the inclusion
of that set in the ambient space. This gives one family of test vectors
and one coefficient bound for all sufficiently small perturbations.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology
open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {D : Set E}

private theorem moving_orthogonal (hB : ∀ u v, B v u = conj (B u v))
    (hc : Continuous (fun t : E × E => B t.1 t.2)) (hd : Dense D) (n : ℕ)
    (hn : ∀ m < n, ¬ IndexLE B m) :
    ∃ (e : Fin n → D) (a : (D → E) → Fin n → Fin n → ℂ),
      (∀ i j, ContinuousAt (fun T => a T i j) Subtype.val) ∧
      ∀ᶠ T in 𝓝 (Subtype.val : D → E), ∀ i j,
        B (∑ l, a T i l • T (e l)) (∑ l, a T j l • T (e l)) =
          if i = j then -1 else 0 := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun _ => Fin.elim0, fun i => Fin.elim0 i,
      Eventually.of_forall (fun _ i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨e,a,ha,ho⟩ := ih (fun m hm => hn m (Nat.lt_succ_of_lt hm))
    let T₀ := (Subtype.val : D → E)
    let v (T : D → E) (i : Fin n) := ∑ l, a T i l • T (e l)
    have hv (i) : ContinuousAt (fun T => v T i) T₀ :=
      tendsto_finsetSum _ fun l _ =>
        (ha i l).tendsto.smul ((continuous_apply (e l)).tendsto T₀)
    obtain ⟨y,hy,hneg⟩ := exists_negative_dense_pivot (hn n (Nat.lt_succ_self n))
      (v T₀) hc hd
    let p : D := ⟨y,hy⟩
    let u (T : D → E) := T p
    let b (T : D → E) (i : Fin n) := B (u T) (v T i)
    let r (T : D → E) := remainder B (v T) (u T)
    let d (T : D → E) := pivotScale B (r T)
    have hu : ContinuousAt u T₀ := (continuous_apply p).continuousAt
    have hb (i) : ContinuousAt (fun T => b T i) T₀ :=
      hc.continuousAt.comp (hu.prodMk (hv i))
    have hr : ContinuousAt r T₀ :=
      hu.tendsto.add (tendsto_finsetSum _ fun i _ => (hb i).tendsto.smul (hv i))
    have he : ContinuousAt (fun T => (B (r T) (r T)).re) T₀ :=
      Complex.continuous_re.continuousAt.comp (hc.continuousAt.comp (hr.prodMk hr))
    change (B (r T₀) (r T₀)).re < 0 at hneg
    have hscale : ContinuousAt d T₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        (he.neg.sqrt.inv₀ (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne')
    refine ⟨Fin.cons p e, fun T => pivotRows (a T) (b T) (d T),
      pivotRows_continuousAt ha hb hscale, ?_⟩
    filter_upwards [ho, he.eventually (gt_mem_nhds hneg)] with T hT hnegT
    have hcons : (fun l => T ((Fin.cons p e : Fin (n+1) → D) l)) = Fin.cons (u T) (T ∘ e) := by
      funext i
      cases i using Fin.cases <;> rfl
    have hrow : (fun i => ∑ l, pivotRows (a T) (b T) (d T) i l • T ((Fin.cons p e : Fin (n+1) → D) l)) =
        Fin.cons (d T • r T) (v T) := by
      have h := pivotRows_apply (a T) (b T) (d T) (u T) (T ∘ e)
      rw [← hcons] at h
      exact h
    intro i j
    rw [show (∑ l, pivotRows (a T) (b T) (d T) i l • T ((Fin.cons p e : Fin (n+1) → D) l)) = _
      from congrFun hrow i, show (∑ l, pivotRows (a T) (b T) (d T) j l • T ((Fin.cons p e : Fin (n+1) → D) l)) = _
      from congrFun hrow j]
    exact add_negative_pivot hB (e := v T) hT (u T) hnegT i j

#print axioms moving_orthogonal
/-- A pointwise approximation on a dense set gives a maximal negative
family with uniformly bounded coefficients in finitely many approximate
vectors. No linearity of the approximation is needed. -/
theorem moving_negative_basis_of_dense {k : ℕ} (hk : IndexLE B k)
    (hB : ∀ u v, B v u = conj (B u v))
    (hc : Continuous (fun t : E × E => B t.1 t.2)) (hd : Dense D)
    {ι : Type*} {l : Filter ι} (S : ι → E → E)
    (hs : ∀ e ∈ D, Tendsto (fun σ => S σ e) l (𝓝 e)) :
    ∃ n : ℕ, n ≤ k ∧ IndexLE B n ∧ ∃ (e : Fin n → E) (C : ℝ), 0 < C ∧
      (∀ i, e i ∈ D) ∧ ∀ᶠ σ in l, ∃ a : Fin n → Fin n → ℂ,
        (∀ i j, ‖a i j‖ ≤ C) ∧ ∀ i j,
        B (∑ r, a i r • S σ (e r)) (∑ r, a j r • S σ (e r)) =
          if i = j then -1 else 0 := by
  classical
  have hex : ∃ m, IndexLE B m := ⟨k,hk⟩
  let n := Nat.find hex
  obtain ⟨e,a,ha,ho⟩ := moving_orthogonal hB hc hd n (fun m hm => Nat.find_min hex hm)
  let T₀ := (Subtype.val : D → E)
  obtain ⟨M,hM⟩ := (Set.finite_range (fun p : Fin n × Fin n => ‖a T₀ p.1 p.2‖)).bddAbove
  let C := max M 0 + 1
  have hC : 0 < C := by unfold C; positivity
  have hb : ∀ᶠ T in 𝓝 T₀, ∀ i j, ‖a T i j‖ ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hij : ‖a T₀ i j‖ ≤ M := hM ⟨(i,j),rfl⟩
    have hlt : ‖a T₀ i j‖ < C := lt_of_le_of_lt (hij.trans (le_max_left _ _))
      (lt_add_one _)
    exact (ha i j).norm.eventually (ge_mem_nhds hlt)
  have ht : Tendsto (fun σ (e : D) => S σ e) l (𝓝 T₀) :=
    tendsto_pi_nhds.mpr (fun x => hs x x.property)
  refine ⟨n, Nat.find_min' hex hk, Nat.find_spec hex, fun i => e i, C, hC,
    fun i => (e i).property, ?_⟩
  filter_upwards [ht.eventually (hb.and ho)] with σ hσ
  exact ⟨a (fun x => S σ x), hσ.1, hσ.2⟩

#print axioms moving_negative_basis_of_dense
end Wigner.NegativeCorrection
