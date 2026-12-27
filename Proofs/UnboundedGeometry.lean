module
public import UnboundedDirection
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-!
# The planar geometric reduction in Theorem 3.1

The reduction holds up to equality almost everywhere for the original
set. Only the frontier of a convex set is discarded. In particular,
no assumption about measurability of individual endpoint fibers is needed.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology Set MeasureTheory Wigner.Fock

variable {K : Set ℂ}

private theorem upward_section (hu : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • Complex.I ∈ K)
    {x y w : ℝ} (h : Complex.mk x y ∈ K) (hw : y ≤ w) :
    Complex.mk x w ∈ K := by
  have he : Complex.mk x y + (w-y) • Complex.I = Complex.mk x w := by
    apply Complex.ext <;> simp
  rw [← he]
  exact hu _ h _ (sub_nonneg.mpr hw)

/-- A single complete vertical line supplies a downward recession
direction. Thus every nonempty fiber is a complete line. -/
theorem cylinder_of_vertical_line (hk : IsClosed K) (hc : Convex ℝ K)
    (hu : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • Complex.I ∈ K)
    {x : ℝ} (hl : ∀ y, Complex.mk x y ∈ K) :
    K = Complex.re ⁻¹' (Complex.re '' K) := by
  let d (n : ℕ) := (n:ℝ) + 1
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  let p (n : ℕ) := (x:ℂ) - d n • Complex.I
  have hp (n) : p n ∈ K := by
    have he : p n = Complex.mk x (-d n) := by
      apply Complex.ext <;> simp [p]
    rw [he]
    exact hl _
  have hv : Tendsto (fun n => (d n)⁻¹ • p n) atTop (𝓝 (-Complex.I)) := by
    have h := (ht.inv_tendsto_atTop.smul (tendsto_const_nhds (x := (x:ℂ)))).sub
      (tendsto_const_nhds (x := Complex.I))
    simp only [zero_smul,zero_sub] at h
    apply h.congr'
    filter_upwards with n
    simp only [Pi.inv_apply,p,smul_sub,smul_smul,inv_mul_cancel₀ (hd n).ne',one_smul]
  have hdown := recession_of_limit hk hc hp (fun n => (inv_pos.mpr (hd n)).le)
    ht.inv_tendsto_atTop hv
  refine Subset.antisymm (subset_preimage_image _ _) ?_
  rintro z ⟨w,hw,he⟩
  rcases le_total w.im z.im with h|h
  · have ht' := hu w hw _ (sub_nonneg.mpr h)
    rwa [show w + (z.im-w.im) • Complex.I = z by
      apply Complex.ext <;> simp [he]] at ht'
  · have ht' := hdown w hw _ (sub_nonneg.mpr h)
    rwa [show w + (w.im-z.im) • -Complex.I = z by
      apply Complex.ext <;> simp [he]] at ht'

/-- In the absence of a complete line the infimum of each nonempty
vertical section is attained. This includes any endpoint fibers. -/
theorem convex_epigraph_of_no_line (hk : IsClosed K) (hc : Convex ℝ K)
    (hu : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • Complex.I ∈ K)
    (hl : ¬ ∃ x : ℝ, ∀ y, Complex.mk x y ∈ K) :
    ∃ f : ℝ → ℝ, ConvexOn ℝ (Complex.re '' K) f ∧
      K = {z : ℂ | z.re ∈ Complex.re '' K ∧ f z.re ≤ z.im} := by
  let S (x : ℝ) := {y : ℝ | Complex.mk x y ∈ K}
  let f (x : ℝ) := sInf (S x)
  have hb (x) : BddBelow (S x) := by
    obtain ⟨y,hy⟩ := not_forall.mp (fun h => hl ⟨x,h⟩)
    exact ⟨y,fun w hw => le_of_not_ge (fun h => hy (upward_section hu hw h))⟩
  have hg (x) (hx : x ∈ Complex.re '' K) : Complex.mk x (f x) ∈ K := by
    have hm : Continuous (Complex.mk x) := by
      have he : Complex.mk x = fun y : ℝ => (x:ℂ)+y*Complex.I := by
        funext y
        apply Complex.ext <;> simp
      rw [he]
      fun_prop
    have hs : IsClosed (S x) := hk.preimage hm
    apply hs.csInf_mem _ (hb x)
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨z.im,hz⟩
  refine ⟨f, ⟨hc.linear_image Complex.reCLM.toLinearMap,?_⟩, ?_⟩
  · intro x hx y hy a b ha hb' hab
    have h := hc (hg x hx) (hg y hy) ha hb' hab
    apply csInf_le (hb _)
    change Complex.mk (a • x + b • y) (a • f x + b • f y) ∈ K
    convert h using 1
    apply Complex.ext <;> simp
  · ext z
    exact ⟨fun hz => ⟨mem_image_of_mem _ hz,csInf_le (hb z.re) hz⟩,
      fun h => upward_section hu (hg _ h.1) h.2⟩

#print axioms cylinder_of_vertical_line
#print axioms convex_epigraph_of_no_line

private theorem ae_between (hc : Convex ℝ K) {S : Set ℂ}
    (hl : interior K ⊆ S) (hr : S ⊆ K) :
    K =ᵐ[volume] S :=
  ((subset_closure.eventuallySubset.trans (ae_subset.2 (hc.addHaar_frontier volume))).trans
    hl.eventuallySubset).antisymm hr.eventuallySubset

/-- Up to null sets the projection can always be replaced by its
nonempty open interior. -/
theorem upright_set_geometry (hk : IsClosed K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (hu : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • Complex.I ∈ K) :
    ∃ D : Set ℝ, IsOpen D ∧ D.Nonempty ∧ Convex ℝ D ∧
      ((K =ᵐ[volume] Complex.re ⁻¹' D) ∨
        ∃ f : ℝ → ℝ, ConvexOn ℝ D f ∧ ContinuousOn f D ∧
          K =ᵐ[volume] {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) := by
  let D := interior (Complex.re '' K)
  have hD : Convex ℝ D := (hc.linear_image Complex.reCLM.toLinearMap).interior
  have hproj (z : ℂ) (hz : z ∈ interior K) : z.re ∈ D :=
    Complex.isOpenMap_re.image_interior_subset K (mem_image_of_mem _ hz)
  obtain ⟨z,hz⟩ := hi
  refine ⟨D,isOpen_interior,⟨z.re,hproj z hz⟩,hD,?_⟩
  by_cases hl : ∃ x : ℝ, ∀ y, Complex.mk x y ∈ K
  · obtain ⟨x,hx⟩ := hl
    left
    apply ae_between hc (fun z hz => hproj z hz)
    intro w hw
    have hmem : w.re ∈ Complex.re '' K := interior_subset (show w.re ∈ D from hw)
    rw [cylinder_of_vertical_line hk hc hu hx]
    exact hmem
  · obtain ⟨f,hf,he⟩ := convex_epigraph_of_no_line hk hc hu hl
    right
    refine ⟨f,hf.subset interior_subset hD,hf.continuousOn_interior,ae_between hc ?_ ?_⟩
    · intro w hw
      have hmem : w ∈ {z : ℂ | z.re ∈ Complex.re '' K ∧ f z.re ≤ z.im} :=
        he ▸ (show w ∈ K from interior_subset hw)
      exact ⟨hproj w hw,hmem.2⟩
    · intro w hw
      exact he.symm ▸ (show w ∈ {z : ℂ | z.re ∈ Complex.re '' K ∧ f z.re ≤ z.im}
        from ⟨interior_subset hw.1, hw.2⟩)

/-- An arbitrary unbounded planar convex set with nonempty interior
is, after a physical rotation and up to null sets, either a cylinder
over an open interval or the epigraph of a continuous convex function
on an open interval. The interval is allowed to be the whole line. -/
theorem unbounded_convex_geometry (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K) :
    ∃ (θ : ℝ) (D : Set ℝ), IsOpen D ∧ D.Nonempty ∧ Convex ℝ D ∧
      ((planeRotation θ ⁻¹' K =ᵐ[volume] Complex.re ⁻¹' D) ∨
        ∃ f : ℝ → ℝ, ConvexOn ℝ D f ∧ ContinuousOn f D ∧
          planeRotation θ ⁻¹' K =ᵐ[volume] {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) := by
  have huc : ¬ Bornology.IsBounded (closure K) := fun h => hu (h.subset subset_closure)
  obtain ⟨θ, hθ⟩ := exists_upward_rotation isClosed_closure hc.closure huc
  let F := planeRotation θ
  have hcv : Convex ℝ (F ⁻¹' K) := hc.linear_preimage F.toLinearEquiv.toLinearMap
  have hci : (interior (F ⁻¹' K)).Nonempty := by
    obtain ⟨z,hz⟩ := hi
    exact ⟨F.symm z,preimage_interior_subset_interior_preimage F.continuous
      (show F.symm z ∈ F ⁻¹' interior K from by simpa using hz)⟩
  have he : F ⁻¹' closure K = closure (F ⁻¹' K) := F.toHomeomorph.preimage_closure _
  change ∀ z ∈ F ⁻¹' closure K, ∀ t : ℝ, 0 ≤ t →
    z + t • Complex.I ∈ F ⁻¹' closure K at hθ
  rw [he] at hθ
  obtain ⟨D,ho,hn,hd,h⟩ := upright_set_geometry isClosed_closure hcv.closure
    (hci.mono (interior_mono subset_closure)) hθ
  have hae := (closure_ae_eq_of_null_frontier (hcv.addHaar_frontier volume)).symm
  refine ⟨θ,D,ho,hn,hd,?_⟩
  rcases h with h|⟨f,hf,hcont,h⟩
  · exact Or.inl (hae.trans h)
  · exact Or.inr ⟨f,hf,hcont,hae.trans h⟩

#print axioms upright_set_geometry
#print axioms unbounded_convex_geometry
end Wigner.NegativeCorrection
