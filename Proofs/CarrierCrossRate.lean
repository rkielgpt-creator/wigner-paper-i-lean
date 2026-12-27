module
public import CarrierRectangle
public import CarrierAssignment
public import CarrierDeterminant

@[expose] public section

/-!
# Cross-block determinant after choosing the carrier samples

OUR-ADAPTATION of Ryan Kielhorn's Paper I, unbounded.tex 365–377.
Shorten the two arcs and let their mixed derivative select the matching.
-/
noncomputable section
open scoped Topology
open Set Filter

namespace Wigner.NegativeCorrection

theorem exists_carrier_cross_rate {α : Type*} {l : Filter α} [l.NeBot]
    {τ : α → ℝ} {N : ℕ} {K : α → ℝ → ℝ → ℂ}
    {D G H : ℝ → ℝ → ℝ} {u v η : ℝ} (hη : 0 < η)
    (hDcont : ContinuousAt D.uncurry (u,v))
    (hd : ∀ᶠ p in 𝓝 (u,v), HasDerivAt (fun t => D t p.2) (G p.1 p.2) p.1 ∧
      HasDerivAt (G p.1) (H p.1 p.2) p.2)
    (hc : ∀ᶠ p in 𝓝 (u,v), ContinuousAt H.uncurry p) (hH : H u v ≠ 0)
    (hτ : Tendsto τ l atTop) (hne : ∀ x y, ∀ᶠ t in l, K t x y ≠ 0)
    (hD : ∀ x y, Tendsto (fun t => (τ t)⁻¹ * Real.log ‖K t x y‖) l (𝓝 (D x y))) :
    ∃ x y : Fin N → ℝ, StrictMono x ∧ StrictMono y ∧
      (N : ℝ) * (D u v - η) ≤ liminf
        (fun t => (τ t)⁻¹ * Real.log ‖(Matrix.of fun i j => K t (x i) (y j)).det‖) l := by
  obtain ⟨r,hr,hs⟩ := exists_carrier_rectangle_sign hd hc hH
  have hnear : ∀ᶠ p in 𝓝 (u,v), D u v - η < D p.1 p.2 :=
    hDcont.tendsto.eventually_const_lt (show D u v - η < D u v from sub_lt_self _ hη)
  obtain ⟨a,ha,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ := min r a
  have hδ : 0 < δ := lt_min hr ha
  let e := δ / ((N : ℝ)+1)
  have he : 0 < e := div_pos hδ (by positivity)
  let shift (i : Fin N) := (i.val : ℝ)*e
  have hshift : StrictMono shift := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) he
  have hsmall (i : Fin N) : 0 ≤ shift i ∧ shift i < δ := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) he.le, ?_⟩
    have hi : (i.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : i.val < N + 1)
    calc
      shift i < ((N : ℝ)+1)*e := mul_lt_mul_of_pos_right hi he
      _ = δ := by dsimp [e]; field_simp
  let x (i : Fin N) := u + shift i
  let y (i : Fin N) := v + shift i
  have hx : StrictMono x := fun _ _ h => add_lt_add_right (hshift h) _
  have hy : StrictMono y := fun _ _ h => add_lt_add_right (hshift h) _
  have hxI (i) : x i ∈ Ioo (u-r) (u+r) := by
    exact ⟨by dsimp [x]; linarith [(hsmall i).1],
      add_lt_add_right ((hsmall i).2.trans_le (min_le_left r a)) _⟩
  have hyI (i) : y i ∈ Ioo (v-r) (v+r) := by
    exact ⟨by dsimp [y]; linarith [(hsmall i).1],
      add_lt_add_right ((hsmall i).2.trans_le (min_le_left r a)) _⟩
  obtain ⟨ρ,hρ⟩ := exists_strict_assignment (fun i j => D (x i) (y j))
    (carrier_rectangle_lists hs hx hy hxI hyI)
  refine ⟨x,y,hx,hy,?_⟩
  have hC : ∀ᶠ t in l, ∀ i j, (Matrix.of (fun i j => K t (x i) (y j))) i j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hne (x i) (y j)
  have hlower (i j) : D u v - η ≤ D (x i) (y j) := by
    apply (hball (y := (x i,y j)) ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [x,y,add_sub_cancel_left,abs_of_nonneg (hsmall i).1,abs_of_nonneg (hsmall j).1]
    exact ⟨(hsmall i).2.trans_le (min_le_right r a), (hsmall j).2.trans_le (min_le_right r a)⟩
  simpa only [Fintype.card_fin] using
    liminf_carrier_det_rate hτ hC (fun i j => hD (x i) (y j)) ρ hρ hlower

#print axioms exists_carrier_cross_rate
end Wigner.NegativeCorrection
