module
public import OpposingFilteredWeyl

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped InnerProductSpace SchwartzMap

def cappedBands (s : Finset ℕ) (H : ℝ) (m : ℕ) : Finset ℕ :=
  s.filter fun k => unequalQ m * unequalEta k ≤ H

def excessBands (s : Finset ℕ) (H : ℝ) (m : ℕ) : Finset ℕ :=
  s.filter fun k => ¬ unequalQ m * unequalEta k ≤ H

def rowsWithExcess (s t : Finset ℕ) (H : ℝ) : Finset ℕ :=
  t.filter fun m => (excessBands s H m).Nonempty

theorem retained_scalar_split (R D H : ℝ) (K : ℕ) (t : Finset ℕ)
    (I : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (hI : ∀ k ∈ Finset.range K, k ∉ liveDetunings R D K → I k = 0)
    (hF : ∀ m ∈ t, ∀ k ∈ Finset.range K, k ∉ liveDetunings R D K → F m k = 0) :
    let s := liveDetunings R D K
    (∑ k ∈ Finset.range K, I k) + (∑ m ∈ t, ∑ k ∈ Finset.range K, F m k) =
    (∑ k ∈ s, I k) + (∑ m ∈ t, ∑ k ∈ cappedBands s H m, F m k) +
      ∑ m ∈ rowsWithExcess s t H, ∑ k ∈ excessBands s H m, F m k := by
  intro s
  have hs : s ⊆ Finset.range K := Finset.filter_subset _ _
  have ht : rowsWithExcess s t H ⊆ t := Finset.filter_subset _ _
  have hx : (∑ m ∈ rowsWithExcess s t H, ∑ k ∈ excessBands s H m, F m k) =
      (∑ m ∈ t, ∑ k ∈ excessBands s H m, F m k) := by
    apply Finset.sum_subset ht
    intro m hm hn
    have h : ¬ (excessBands s H m).Nonempty :=
      fun h => hn (Finset.mem_filter.mpr ⟨hm,h⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
  rw [hx,add_assoc,← Finset.sum_add_distrib,Finset.sum_subset hs hI]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.sum_subset hs (hF m hm)]
  exact (Finset.sum_filter_add_sum_filter_not s (fun k => unequalQ m*unequalEta k ≤ H) (F m)).symm

/-- Subtraction takes place on the same Cartesian tensors with the
same spatial multiplier. -/
theorem retained_capped_realization {e l L D : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hL : 64*Real.sqrt (shearB e) ≤ L*l) (hD : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ ∀ χ : ℝ → ℝ, tsupport χ ⊆ Icc (-d) d →
    ∀ R : ℝ, 1 ≤ R → ∀ (n j N K : ℕ) (H : ℝ) (E : ℝ × ℝ → ℝ) (T B : PhysOp 4),
    let s := liveDetunings R D K
    let t := Finset.Ioc n N
    RetainedSelectionRealization e L R l j χ n N K E T →
    RetainedSubsetRealization e L R l j χ n ∅ (rowsWithExcess s t H) (excessBands s H) E B →
    RetainedSubsetRealization e L R l j χ n s t (cappedBands s H) E (T-B) := by
  obtain ⟨d,hd,hoff⟩ := retained_inactive_band hl hl' hL hD
  refine ⟨d,hd,?_⟩
  intro χ hs R hR n j N K H E T B s t hT hB ℓ h g v f hv hf hv₀ hf₀
  have hz := hoff χ hs R K
  rw [sub_apply,inner_sub_right,hT ℓ h g v f hv hf hv₀ hf₀,
    hB ℓ h g v f hv hf hv₀ hf₀]
  apply sub_eq_iff_eq_add.mpr
  simp only [retainedWeylSum,Finset.sum_empty,zero_add]
  refine retained_scalar_split R D H K t _ _ ?_ ?_
  · intro k hk hn
    exact hz k hR hk hn _ _ _ 1 l _ (by simp) _ _ _ _
  · intro m _ k hk hn
    exact hz k hR hk hn _ _ _ (unequalQ m) (1/2) _
      (by linarith only [hl',unequalQ_one_le m]) _ _ _ _

#print axioms retained_scalar_split
#print axioms retained_capped_realization
end Wigner.Opposing.Tube
