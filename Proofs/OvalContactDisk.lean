module
public import OvalConvexRadial

@[expose] public section

/-! The normalized triangle and contact disk in the local converse. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric Wigner.Fock
open scoped Pointwise

theorem normalizedTriangle_mem {K : Set ℂ} (hc : Convex ℝ K) {l x y : ℝ}
    (hl : 0 < l) (h0 : (0:ℂ) ∈ K) (hp : (⟨l,2*l⟩ : ℂ) ∈ K)
    (hm : (⟨l,-(2*l)⟩ : ℂ) ∈ K)
    (hx : 0 ≤ x) (hxl : x ≤ l) (hy : |y| ≤ 2*x) : (⟨x,y⟩ : ℂ) ∈ K := by
  rcases hx.eq_or_lt with hz | hx'
  · subst x
    have hy' : y = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hy) (abs_nonneg _))
    subst y
    exact h0
  let t := x/l
  let q := (y/(2*x)+1)/2
  have ht : 0 ≤ t := div_nonneg hx hl.le
  have ht1 : t ≤ 1 := (div_le_one₀ hl).2 hxl
  have hy' := abs_le.mp hy
  have h2x : 0 < 2*x := by positivity
  have hq : 0 ≤ q := by
    have h := (le_div_iff₀ h2x).2 (show -1*(2*x) ≤ y by linarith [hy'.1])
    dsimp [q]
    linarith
  have hq1 : q ≤ 1 := by
    have h := (div_le_one₀ h2x).2 hy'.2
    dsimp [q]
    linarith
  have hbase : (1-q) • (⟨l,-(2*l)⟩ : ℂ) + q • (⟨l,2*l⟩ : ℂ) ∈ K :=
    hc hm hp (sub_nonneg.mpr hq1) hq (by ring)
  have htri := hc h0 hbase (sub_nonneg.mpr ht1) ht (by ring)
  convert htri using 1
  apply Complex.ext <;> simp only [smul_zero,zero_add,Complex.smul_re,Complex.smul_im,
    Complex.add_re,Complex.add_im] <;>
    dsimp [t,q] <;> field_simp <;> ring

private theorem abs_components_bound (z : ℂ) :
    2 * |z.re| + |z.im| ≤ √5 * ‖z‖ := by
  have hn : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h5 : (√(5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (|z.re|-2*|z.im|),sq_abs z.re,sq_abs z.im,
    show (√(5:ℝ) * ‖z‖)^2=5*‖z‖^2 by rw [mul_pow,h5]]

theorem normalizedContact_disk_and_ray {K : Set ℂ} (hc : Convex ℝ K)
    {l d : ℝ} (hd : 0 < d) (hdl : 2*d ≤ l)
    (h0 : (0:ℂ) ∈ K) (hn : (0:ℂ) ∉ interior K)
    (hL : (l:ℂ) ∈ interior K)
    (hp : (⟨l,2*l⟩ : ℂ) ∈ K) (hm : (⟨l,-(2*l)⟩ : ℂ) ∈ K) :
    ball (0:ℂ) (2*d/√5) ⊆ (fun z : ℂ => (d:ℂ)+z) ⁻¹' K ∧
      ∀ x : ℝ, 0 < x → (((d:ℂ)+( -(x:ℂ))) ∈ K ↔ x ≤ d) := by
  have hl : 0 < l := by linarith
  have h5 : 0 < √(5:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h5' : 2 ≤ √(5:ℝ) := by
    rw [Real.le_sqrt (by norm_num : (0:ℝ) ≤ 2) (by norm_num)]
    norm_num
  constructor
  · intro z hz
    have hnorm : ‖z‖ < 2*d/√5 := by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hd' : 2*d/√5 ≤ d := (div_le_iff₀ h5).2 (by nlinarith [mul_le_mul_of_nonneg_left h5' hd.le])
    have hx' := (Complex.abs_re_le_norm z).trans_lt (hnorm.trans_le hd')
    have ht : 2*|z.re| + |z.im| < 2*d := (abs_components_bound z).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ h5).1 hnorm)
    change (d:ℂ)+z ∈ K
    have he : (d:ℂ)+z = ⟨d+z.re,z.im⟩ := by
      apply Complex.ext <;> simp
    rw [he]
    exact normalizedTriangle_mem hc hl h0 hp hm
      (by linarith [(abs_lt.mp hx').1]) (by linarith [(abs_lt.mp hx').2])
      (by linarith [neg_abs_le z.re])
  · intro x _
    constructor
    · intro hx
      by_contra! hxd
      let t := l/(l+(x-d))
      have hden : 0 < l+(x-d) := by linarith
      have ht : t ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos hl hden,(div_lt_one₀ hden).2 (by linarith)⟩
      have hv : (0:ℂ) ∈ openSegment ℝ (l:ℂ) ((d:ℂ)+ -(x:ℂ)) := by
        have he := lineMap_mem_openSegment ℝ (l:ℂ) ((d:ℂ)+ -(x:ℂ)) ht
        have hzero : AffineMap.lineMap (l:ℂ) ((d:ℂ)+ -(x:ℂ)) t = 0 := by
          rw [AffineMap.lineMap_apply_module']
          simp only [Complex.real_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add,
            ← Complex.ofReal_sub, ← Complex.ofReal_mul]
          norm_cast
          dsimp [t]
          field_simp
          ring
        rwa [hzero] at he
      exact hn (hc.openSegment_interior_self_subset_interior hL hx hv)
    · intro hx
      have he : (d:ℂ)+ -(x:ℂ) = ⟨d-x,0⟩ := by
        apply Complex.ext <;> simp [sub_eq_add_neg]
      rw [he]
      exact normalizedTriangle_mem hc hl h0 hp hm (by linarith) (by linarith) (by simp; linarith)

/-- The normalized radial curve has the exact left contact needed by continuation. -/
theorem normalizedContact_radial_profile {K : Set ℂ} (hk : IsCompact K) (hc : Convex ℝ K)
    {l d : ℝ} (hd : 0 < d) (hdl : 2*d ≤ l)
    (h0 : (0:ℂ) ∈ K) (hn : (0:ℂ) ∉ interior K)
    (hL : (l:ℂ) ∈ interior K)
    (hp : (⟨l,2*l⟩ : ℂ) ∈ K) (hm : (⟨l,-(2*l)⟩ : ℂ) ∈ K) :
    ∃ r : ℝ → ℝ, HasRadialMask ((fun z : ℂ => (d:ℂ)+z) ⁻¹' K) r ∧
      Continuous r ∧ r π = d ∧ (∀ t, 4/5 ≤ (d^2)⁻¹*r t^2) ∧
      radialMomentCurve (fun t => (d^2)⁻¹*r t^2) π = -1 := by
  let H := (fun z : ℂ => (d:ℂ)+z) ⁻¹' K
  obtain ⟨hi,hr⟩ := normalizedContact_disk_and_ray hc hd hdl h0 hn hL hp hm
  have hH : IsCompact H := by
    have he : H = (fun z : ℂ => z-(d:ℂ)) '' K := by
      ext z
      constructor
      · intro hz
        refine ⟨(d:ℂ)+z,hz,?_⟩
        ring
      · rintro ⟨w,hw,rfl⟩
        change (d:ℂ)+(w-d) ∈ K
        convert hw using 1
        ring
    rw [he]
    exact hk.image (continuous_id.sub continuous_const)
  have hC : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    have h := hc hx hy ha hb hab
    change (d:ℂ)+(a • x + b • y) ∈ K
    change a • ((d:ℂ)+x) + b • ((d:ℂ)+y) ∈ K at h
    convert h using 1
    simp only [Complex.real_smul, mul_add]
    have hsum : (a:ℂ)+(b:ℂ) = 1 := by exact_mod_cast hab
    calc
      _ = ((a:ℂ)+(b:ℂ))*(d:ℂ) + ((a:ℂ)*x+(b:ℂ)*y) := by rw [hsum,one_mul]
      _ = _ := by ring
  obtain ⟨B,hB,ho⟩ := hH.isBounded.subset_closedBall_lt 0 0
  have ha : 0 < 2*d/√5 := by positivity
  obtain ⟨r,hR,hbounds,L,hLip⟩ := convexMask_exists_lipschitz_radial hH hC ha hB hi ho
  have he (x : ℝ) : circleMap 0 x π = -(x:ℂ) := by
    simp [circleMap,Complex.exp_mul_I]
  have hrπ : r π = d := by
    apply le_antisymm
    · have hrp : 0 < r π := ha.trans_le (hbounds π).1
      have hm' := (hR.2 π (r π) hrp).2 le_rfl
      rw [he] at hm'
      exact (hr _ hrp).1 hm'
    · apply (hR.2 π d hd).1
      rw [he]
      exact (hr _ hd).2 le_rfl
  have hsπ : (d^2)⁻¹*r π^2 = 1 := by rw [hrπ,inv_mul_cancel₀ (pow_ne_zero _ hd.ne')]
  refine ⟨r,hR,hLip.continuous,hrπ,?_,?_⟩
  · intro t
    have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hbounds t).1 2)
      (inv_nonneg.mpr (sq_nonneg d))
    have h5 : (√(5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
    have he' : (d^2)⁻¹*(2*d/√5)^2 = 4/5 := by
      rw [div_pow,h5]
      field_simp [hd.ne']
      ring
    exact he' ▸ hm'
  · simp [radialMomentCurve, hsπ, Complex.exp_mul_I]

#print axioms normalizedTriangle_mem
#print axioms normalizedContact_disk_and_ray
#print axioms normalizedContact_radial_profile
end Wigner.Oval
