module
public import OvalRealFrontier

@[expose] public section

/-!
Strict convexity from nonzero turning on a convex planar frontier.
An open support segment is locally the whole frontier at each of its
interior points. This would make a nonzero supporting functional constant
on the analytic arc, forcing the Cartesian turning determinant to vanish.
-/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock

variable {K : Set ℂ} {P : PlaneArc} {r : ℝ}

private theorem expand_complex (v w : ℂ) (hv : v ≠ 0) :
    (w/v).re • v + (w/v).im • (Complex.I * v) = w := by
  rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,
    Complex.re_add_im,div_mul_cancel₀ _ hv]

private theorem support_kernel (L : StrongDual ℝ ℂ) {v w : ℂ}
    (hne : L ≠ 0) (hv : v ≠ 0) (hLv : L v = 0) (hLw : L w = 0) :
    w = (w/v).re • v := by
  have hi : L (Complex.I * v) ≠ 0 := by
    intro hi
    apply hne
    ext z
    rw [← expand_complex v z hv,map_add,map_smul,map_smul,hLv,hi]
    simp
  have h := congrArg L (expand_complex v w hv)
  rw [map_add,map_smul,map_smul,hLv,hLw,smul_zero,zero_add,smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_right hi
  simpa only [hz,zero_smul,add_zero] using (expand_complex v w hv).symm

/-- The supporting line through the relative interior of a segment
contains an entire relative neighbourhood of the point in the frontier. -/
private theorem flat_support (hc : Convex ℝ K) {a b z y : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hy : y ∈ interior K) (hne : a ≠ b)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1) (hz : z = p • a + q • b)
    (L : StrongDual ℝ ℂ) (hL : ∀ w ∈ closure K, L w ≤ L z) (hyL : L y < L z) :
    ∀ᶠ w in 𝓝 z, w ∈ frontier K → L w = L z := by
  have hLne : L ≠ 0 := by
    intro he
    simp [he] at hyL
  have hLba : L (b-a) = 0 := by
    have he : L z = p * L a + q * L b := by rw [hz,map_add,map_smul,map_smul]; rfl
    have hu := hL a (subset_closure ha)
    have hv := hL b (subset_closure hb)
    have he' : p * (L z - L a) + q * (L z - L b) = 0 := by
      linear_combination (L z) * hs + he
    have hpa := mul_nonneg hp.le (sub_nonneg.mpr hu)
    have hqb := mul_nonneg hq.le (sub_nonneg.mpr hv)
    have hza := (mul_eq_zero.mp (show p * (L z - L a) = 0 by linarith)).resolve_left hp.ne'
    have hzb := (mul_eq_zero.mp (show q * (L z - L b) = 0 by linarith)).resolve_left hq.ne'
    rw [map_sub]
    linarith
  let d := fun w => (L z - L w)/(L z - L y)
  let U := fun w => (1-d w)⁻¹ • (w - d w • y)
  let m := fun w => ((U w - z)/(b-a)).re
  have hd : ContinuousAt d z := by unfold d; fun_prop
  have hd0 : d z = 0 := by simp [d]
  have hU : ContinuousAt U z := by
    have h1 : 1 - d z ≠ 0 := by rw [hd0]; norm_num
    unfold U
    fun_prop (disch := assumption)
  have hm : ContinuousAt m z := by unfold m; fun_prop
  have hm0 : m z = 0 := by simp [m,U,hd0]
  have hd1 : d z < 1 := by rw [hd0]; exact zero_lt_one
  have hmq : -q < m z := by rw [hm0]; exact neg_lt_zero.mpr hq
  have hmp : m z < p := by rw [hm0]; exact hp
  filter_upwards [hd.eventually_lt continuousAt_const hd1,
    continuousAt_const.eventually_lt hm hmq,hm.eventually_lt continuousAt_const hmp]
    with w hdw hl hu hw
  refine le_antisymm (hL _ hw.1) (le_of_not_gt ?_)
  intro hlt
  have hwpos : 0 < d w := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hyL)
  have h1 := sub_pos.mpr hdw
  have he : (1 - d w) • U w = w - d w • y := smul_inv_smul₀ h1.ne' _
  have hUw : L (U w - z) = 0 := by
    have h := congrArg L he
    rw [map_smul L (1 - d w) (U w),map_sub,map_smul L (d w) y,smul_eq_mul,smul_eq_mul] at h
    have hdiv : d w * (L z - L y) = L z - L w :=
      div_mul_cancel₀ _ (sub_pos.mpr hyL).ne'
    rw [map_sub]
    apply mul_left_cancel₀ h1.ne'
    linear_combination h + hdiv
  have huK : U w ∈ K := by
    have heq : U w - z = m w • (b-a) :=
      support_kernel L hLne (sub_ne_zero.mpr hne.symm) hLba hUw
    have hw' : U w = (p - m w) • a + (q + m w) • b := by
      calc
        _ = m w • (b-a) + z := sub_eq_iff_eq_add.mp heq
        _ = _ := by rw [hz]; module
    rw [hw']
    exact hc ha hb (by linarith) (by linarith) (by linarith)
  apply hw.2
  have hin := hc.combo_interior_self_mem_interior hy huK hwpos h1.le
    (show d w + (1 - d w) = 1 by ring)
  rwa [he,add_sub_cancel] at hin

private theorem dual_coordinate (L : StrongDual ℝ ℂ) (x y : ℝ) :
    L (coordinate x y) = x * L 1 + y * L Complex.I := by
  have he : coordinate x y = x • (1:ℂ) + y • Complex.I := by
    simp [coordinate, Complex.real_smul]
  rw [he,map_add,map_smul,map_smul]
  rfl

private theorem dual_constant_on_arc {X Y : ℝ → ℝ} (hX : AnalyticAt ℝ X r)
    (hY : AnalyticAt ℝ Y r) (L : StrongDual ℝ ℂ) {c : ℝ}
    (h : ∀ᶠ u in 𝓝 r, L (coordinate (X u) (Y u)) = c)
    (ht : deriv X r * deriv (deriv Y) r - deriv Y r * deriv (deriv X) r ≠ 0) :
    L = 0 := by
  let f := fun u => X u * L 1 + Y u * L Complex.I
  let g := fun u => deriv X u * L 1 + deriv Y u * L Complex.I
  have he : f =ᶠ[𝓝 r] fun _ => c := by
    filter_upwards [h] with u hu
    exact (dual_coordinate L (X u) (Y u)).symm.trans hu
  have hg : g =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [hX.eventually_analyticAt,hY.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with u h₁ h₂ h₃
    have hf : HasDerivAt f (g u) u :=
      (h₁.differentiableAt.hasDerivAt.mul_const (L 1)).add
        (h₂.differentiableAt.hasDerivAt.mul_const (L Complex.I))
    have h₄ : f =ᶠ[𝓝 u] fun _ => c := h₃
    exact hf.deriv.symm.trans (h₄.deriv_eq.trans (deriv_const u c))
  have hg' : HasDerivAt g
      (deriv (deriv X) r * L 1 + deriv (deriv Y) r * L Complex.I) r :=
    (hX.deriv.differentiableAt.hasDerivAt.mul_const (L 1)).add
      (hY.deriv.differentiableAt.hasDerivAt.mul_const (L Complex.I))
  have h₁ : deriv X r * L 1 + deriv Y r * L Complex.I = 0 := hg.self_of_nhds
  have h₂ := hg'.deriv.symm.trans (hg.deriv_eq.trans (deriv_const r 0))
  have hx : L 1 = 0 := by
    apply mul_left_cancel₀ ht
    linear_combination deriv (deriv Y) r * h₁ - deriv Y r * h₂
  have hy : L Complex.I = 0 := by
    apply mul_left_cancel₀ ht
    linear_combination deriv X r * h₂ - deriv (deriv X) r * h₁
  ext z
  have hz := dual_coordinate L z.re z.im
  rw [coordinate, Complex.re_add_im, hx, hy, mul_zero, mul_zero, add_zero] at hz
  exact hz

/-- Nonzero turning of the given real Cartesian arcs excludes all flat
segments on the frontier of a convex body. -/
theorem RealAnalyticFrontier.strictConvex (harc : RealAnalyticFrontier K)
    (hc : Convex ℝ K) (hint : (interior K).Nonempty) : StrictConvex ℝ K := by
  intro a ha b hb hne p q hp hq hs
  let z := p • a + q • b
  change z ∈ interior K
  by_contra hz
  have hzF : z ∈ frontier K := ⟨subset_closure (hc ha hb hp.le hq.le hs),hz⟩
  obtain ⟨X,Y,r,hX,hY,he,hbdy,ht⟩ := harc z hzF
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hz
  have hmax : closure K ⊆ {w | L w ≤ L z} := by
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior hint]
    exact closure_minimal (fun w hw => (hL w hw).le)
      (isClosed_le L.continuous continuous_const)
  obtain ⟨y,hy⟩ := hint
  have hflat := flat_support hc ha hb hy hne hp hq hs (show z = _ from rfl) L
    (fun _ hw => hmax hw) (hL _ hy)
  have hcurve : Tendsto (fun u => coordinate (X u) (Y u)) (𝓝 r) (𝓝 z) := by
    rw [← he]
    have hx := hX.continuousAt
    have hy' := hY.continuousAt
    exact (show ContinuousAt (fun u => coordinate (X u) (Y u)) r by
      unfold coordinate; fun_prop).tendsto
  have hconst : ∀ᶠ u in 𝓝 r, L (coordinate (X u) (Y u)) = L z := by
    filter_upwards [hcurve.eventually hflat,hbdy] with u hu hv using hu hv
  have hzero := dual_constant_on_arc hX hY L hconst ht
  have hlt := hL y hy
  rw [hzero] at hlt
  exact lt_irrefl (0:ℝ) hlt

#print axioms RealAnalyticFrontier.strictConvex
end Wigner.Oval
