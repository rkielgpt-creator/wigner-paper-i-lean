module
public import PlaneChart

@[expose] public section

/-!
# Real intervals in the rotated chart

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 112-115. Compact convexity alone
gives two distinct frontier points on every interior chord. A supporting
line may meet the body in a whole segment.
-/

open Set Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

variable {K : Set ℂ}

private def projectionMap (t : ℝ) : ℂ →L[ℝ] ℝ where
  toFun := lineProjection t
  map_add' z w := by simp only [lineProjection, Complex.add_re, Complex.add_im]; ring
  map_smul' r z := by
    simp only [lineProjection, RingHom.id_apply, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul]
    ring
  cont := by unfold lineProjection; fun_prop

/-- Projection commutes with taking the interior of a convex body. -/
theorem projection_interior (hc : Convex ℝ K) (hi : (interior K).Nonempty) (t : ℝ) :
    lineProjection t '' interior K = interior (lineProjection t '' K) := by
  let P := projectionMap t
  have ho : IsOpenMap P := P.isOpenMap fun x => ⟨ray t x 0, lineProjection_ray t x 0⟩
  refine (ho.image_interior_subset K).antisymm ?_
  have hop := ho (interior K) isOpen_interior
  have hcp : Convex ℝ (P '' interior K) := hc.interior.linear_image P.toLinearMap
  have hsub : P '' K ⊆ closure (P '' interior K) := by
    apply Subset.trans _ (image_closure_subset_closure_image P.continuous)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact image_mono subset_closure
  calc
    interior (P '' K) ⊆ interior (closure (P '' interior K)) := interior_mono hsub
    _ = interior (P '' interior K) :=
      hcp.interior_closure_eq_interior_of_nonempty_interior (by
        rw [hop.interior_eq]
        exact hi.image P)
    _ = P '' interior K := hop.interior_eq

/-- Each vertical coordinate is an isometric parametrization of its line. -/
theorem isometry_ray (t x : ℝ) : Isometry (ray t x) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ray, ray, coordinate, coordinate,
    ← mul_sub, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub]
  rw [norm_mul, norm_mul, Complex.norm_real]
  simp

private lemma convex_fiber (hc : Convex ℝ K) (t x : ℝ) :
    Convex ℝ {y | ray t x y ∈ K} := by
  intro u hu v hv a b ha hb hab
  have he : ray t x (a • u + b • v) = a • ray t x u + b • ray t x v := by
    simp only [smul_eq_mul, ray, coordinate, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination -(circleMap 0 1 t * (x : ℂ)) * hab'
  change ray t x (a • u + b • v) ∈ K
  rw [he]
  exact hc hu hv ha hb hab

/-- A projection value has a representative on the corresponding rotated line. -/
lemma exists_ray_of_mem_projection {t x : ℝ} (hx : x ∈ lineProjection t '' K) :
    ∃ y, ray t x y ∈ K := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨⟨u, v⟩, rfl⟩ := (planeChart t).surjective z
  rw [planeChart_apply] at hz
  rw [planeChart_apply, lineProjection_ray]
  exact ⟨v, hz⟩

/-- Projected endpoints straddle zero. Over the open projected interval,
the two ends of the closed fiber are distinct points of the frontier. -/
theorem chord_fibers (hk : IsCompact K) (hc : Convex ℝ K) (h0 : (0 : ℂ) ∈ interior K)
    (t : ℝ) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ lineProjection t '' K = Icc a b ∧
      ∀ x ∈ Icc a b, ∃ p q : ℝ, p ≤ q ∧ {y | ray t x y ∈ K} = Icc p q ∧
        ray t x p ∈ frontier K ∧ ray t x q ∈ frontier K ∧ (x ∈ Ioo a b → p < q) := by
  have hP : Continuous (lineProjection t) := (projectionMap t).continuous
  have him := eq_Icc_of_connected_compact
    ((hc.isConnected ⟨0, interior_subset h0⟩).image _ hP.continuousOn) (hk.image hP)
  have hi := projection_interior hc ⟨0, h0⟩ t
  rw [him, interior_Icc] at hi
  have hz : (0 : ℝ) ∈ lineProjection t '' interior K := ⟨0, h0, by simp [lineProjection]⟩
  rw [hi] at hz
  refine ⟨_, _, hz.1, hz.2, him, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := exists_ray_of_mem_projection (him.symm ▸ hx)
  have hy := isometry_ray t x
  have hf := eq_Icc_of_connected_compact ((convex_fiber hc t x).isConnected ⟨u, hu⟩)
    (hy.isClosedEmbedding.isCompact_preimage hk)
  let p := sInf {y | ray t x y ∈ K}
  let q := sSup {y | ray t x y ∈ K}
  have hI : ray t x ⁻¹' K = Icc p q := hf
  have hpq : p ≤ q := nonempty_Icc.mp (hI ▸ (show (ray t x ⁻¹' K).Nonempty from ⟨u, hu⟩))
  have hint : ray t x ⁻¹' interior K ⊆ Ioo p q := by
    rw [← interior_Icc, ← hI]
    exact preimage_interior_subset_interior_preimage hy.continuous
  refine ⟨p, q, hpq, hf, ⟨subset_closure ?_, fun h => (lt_irrefl p) (hint h).1⟩,
    ⟨subset_closure ?_, fun h => (lt_irrefl q) (hint h).2⟩, ?_⟩
  · exact (show p ∈ ray t x ⁻¹' K from hI.symm ▸ left_mem_Icc.mpr hpq)
  · exact (show q ∈ ray t x ⁻¹' K from hI.symm ▸ right_mem_Icc.mpr hpq)
  · intro h
    obtain ⟨v, hv⟩ := exists_ray_of_mem_projection (hi.symm ▸ h)
    exact (hint hv).1.trans (hint hv).2

#print axioms chord_fibers

end Wigner.Strip.Chord
