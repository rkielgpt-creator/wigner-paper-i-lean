module
public import CompareOrdered

@[expose] public section

/-! The input bound for both orders of the scales, in the notation
of the physical off-energy estimate. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator Real
variable {d : ℕ} {P Q : Mat d}

theorem profileVector_half (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (hscalar : SpProfileInput P Q) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ R r N : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ → 0 < N →
      ∀ v : PhysicalH d, ‖v‖ ≤ 1 → Band N v →
      ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex), (∀ p ∈ s, p.1 ≤ p.2) →
        ‖profileVector P Q s R r n a b v‖ ≤ C := by
  have hp' : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  obtain ⟨u,hu,hc⟩ := localPhysical_cont hd hp' hq
  obtain ⟨r₀,C,hr₀,hC,hh⟩ := profile_transfer hd hp hq hscalar
  refine ⟨min 1 (min r₀ (u/2)),C,by positivity,hC,?_⟩
  intro R r N hR hr hr' hN v hv hb n a b s hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  rw [profileVector_ordered hR hr h₁ (by linarith : 2*r ≤ u) hs n a b v (hc v)]
  exact hh R r N hR hr h₃ hN v hv hb n a b _

theorem profileVector_bands (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (h₁ : SpProfileInput P Q) (h₂ : SpProfileInput Q P) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ R r N : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ → 0 < N →
      ∀ v : PhysicalH d, ‖v‖ ≤ 1 → Band N v →
      ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex),
        ‖profileVector P Q s R r n a b v‖ ≤ C := by
  have hp' : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  have hq' : Q.IsSymm := by simpa [IsSymm] using hq.isHermitian.eq
  obtain ⟨r₁,C₁,hr₁,hC₁,h⟩ := profileVector_half hd hp hq' h₁
  obtain ⟨r₂,C₂,hr₂,hC₂,g⟩ := profileVector_half hd hq hp' h₂
  refine ⟨min r₁ r₂,C₁+C₂,by positivity,by positivity,?_⟩
  intro R r N hR hr hr' hN v hv hb n a b s
  obtain ⟨hr₃,hr₄⟩ := le_min_iff.mp hr'
  let f := fun p : MaskIndex => p.1 ≤ p.2
  have he : profileVector P Q s R r n a b v =
      profileVector P Q (s.filter f) R r n a b v +
      profileVector P Q (s.filter fun p => ¬f p) R r n a b v := by
    exact (Finset.sum_filter_add_sum_filter_not _ f _).symm
  rw [he,profileVector_swap P Q (s.filter fun p => ¬f p)]
  refine (norm_add_le _ _).trans (add_le_add (h R r N hR hr hr₃ hN v hv hb n a b _
    (fun p hp₀ => (Finset.mem_filter.mp hp₀).2)) (g R r N hR hr hr₄ hN v hv hb n b a _ ?_))
  intro p hp₀
  obtain ⟨q,hq₀,rfl⟩ := Finset.mem_image.mp hp₀
  exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hq₀).2)

#print axioms profileVector_bands
end Flandrin.Graph
