module
public import OpposingExtGap

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Metric Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

def region := closedBall (0:Vars) 1 ×ˢ closedBall (0:Geom) 1

theorem region_compact : IsCompact region :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

variable {e δ μ A a R s T d u v : ℝ}

theorem gap_pos (w : RetainedWindows e δ μ A a R s T d u v) : 0 < gap μ :=
  lt_min (by norm_num) (half_pos w.window.initial.band.lower)

theorem slope_gap (w : RetainedWindows e δ μ A a R s T d u v) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ h ∈ closedBall (0:Vars) r, ∀ X Y : Four,
      exteriorMask s a R T Y X ≠ 0 → ∀ z ∈ band,
        gap μ/2 ≤ |slope (shearB e) ((h,data X Y),z)| := by
  let b := shearB e
  let S := closedBall (0:Geom) 1 ×ˢ band
  let D := {p : Vars × (Geom × ℝ) |
    |slope b ((0,p.2.1),p.2.2)-slope b ((p.1,p.2.1),p.2.2)| < gap μ/2}
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have ho : IsOpen D := by
    have hs : Continuous (slope b) := (slope_smooth (shear_pos e)).continuous
    exact isOpen_lt (by fun_prop) continuous_const
  have h₀ : {(0:Vars)} ×ˢ S ⊆ D := by
    intro p hp
    show |slope b ((0,p.2.1),p.2.2)-slope b ((p.1,p.2.1),p.2.2)| < _
    rw [mem_singleton_iff.mp hp.1,sub_self,abs_zero]
    exact half_pos (gap_pos w)
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hc ho h₀
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton _)))
  refine ⟨min (r/2) 1,lt_min (half_pos hr) one_pos,min_le_right _ _,?_⟩
  intro h hh X Y hm z hz
  have hu := hr' (mem_ball.mpr ((mem_closedBall.mp hh).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))))
  have ht : |slope b ((0,data X Y),z)-slope b ((h,data X Y),z)| < gap μ/2 :=
    hUV (show (h,data X Y,z) ∈ U ×ˢ V from ⟨hu,hV ⟨data_mem X Y,hz⟩⟩)
  have he := exterior_gap w hz X Y hm
  unfold b at ht
  linarith only [ht,he,abs_sub_abs_le_abs_sub (slope (shearB e) ((0,data X Y),z))
    (slope (shearB e) ((h,data X Y),z))]

def inverse (b μ : ℝ) (r : Chart) : ℂ := Wide.reciprocal (gap μ/2) (slope b r)

theorem inverse_smooth {b : ℝ} (hb : 1 ≤ b) (μ : ℝ) : ContDiff ℝ ∞ (inverse b μ) :=
  Complex.ofRealCLM.contDiff.comp ((Wide.reciprocal_smooth _).comp (slope_smooth hb))

theorem exterior_inverse (w : RetainedWindows e δ μ A a R s T d u v) (N : ℕ) :
    ∃ r D : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ D ∧ ∀ h ∈ closedBall (0:Vars) r, ∀ X Y : Four,
      exteriorMask s a R T Y X ≠ 0 →
      Wide.UniformInverse N D band (fun z => slope (shearB e) ((h,data X Y),z)) := by
  obtain ⟨r,hr,hr₁,h⟩ := slope_gap w
  have hi := inverse_smooth (shear_pos e) μ
  obtain ⟨D,hD,h₀⟩ := Wide.compact_slices hi region_compact
    (show IsCompact band from isCompact_Icc) N
  refine ⟨r,D,hr,hr₁,hD,?_⟩
  intro p hp X Y hm
  refine ⟨fun z => inverse (shearB e) μ ((p,data X Y),z),
    hi.comp (contDiff_const.prodMk contDiff_id),?_,
    h₀ (p,data X Y) ⟨closedBall_subset_closedBall hr₁ hp,data_mem X Y⟩⟩
  intro z hz
  have hh := h p hp X Y hm z hz
  have hx := half_pos (gap_pos w)
  dsimp only [inverse]
  rw [Wide.reciprocal_eq hx hh,← Complex.ofReal_mul,
    inv_mul_cancel₀ (abs_pos.mp (hx.trans_le hh)),Complex.ofReal_one]

#print axioms region_compact
#print axioms gap_pos
#print axioms slope_gap
#print axioms inverse_smooth
#print axioms exterior_inverse
end Wigner.Opposing.Tube.Ext
