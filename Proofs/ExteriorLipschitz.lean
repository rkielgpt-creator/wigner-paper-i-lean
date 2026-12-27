module
public import ExteriorDensity

@[expose] public section

/-! Uniform spatial Lipschitz control of the physical exterior filter and
its trimmed density. The integrated chord length is the area of K. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Wigner.Strip.Interior

variable {K : Set ℂ} {η t x y : ℝ}

private theorem chord_length_mass (hk : IsCompact K) (t : ℝ) :
    let L := fun u : ℝ => volume.real {p | ray t u p ∈ K}
    Integrable L ∧ (∫ u, L u) = volume.real K := by
  intro L
  have ha : Integrable (K.indicator fun _ => (1:ℂ)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hi : Integrable (chordSlice K t) := radonSlice_integrable ha t
  have he := integral_radonSlice ha t
  change (∫ u, chordSlice K t u) = _ at he
  rw [integral_indicator hk.measurableSet, setIntegral_const, Complex.real_smul, mul_one] at he
  simp_rw [chordSlice_eq_length hk.measurableSet, integral_complex_ofReal] at he
  refine ⟨?_, Complex.ofReal_injective he⟩
  have hr : Integrable (fun x => (chordSlice K t x).re) := hi.re
  simp_rw [chordSlice_eq_length hk.measurableSet, Complex.ofReal_re] at hr
  exact hr

private theorem kernel_lipschitz {u : ℝ} (hη : 0 < η)
    (hx : η ≤ |x-u|) (hy : η ≤ |y-u|) :
    |((x-u)^2)⁻¹ - ((y-u)^2)⁻¹| ≤ (2/η^3)*|x-y| := by
  have hxn := abs_pos.mp (hη.trans_le hx)
  have hyn := abs_pos.mp (hη.trans_le hy)
  have hd : |(x-u)⁻¹ - (y-u)⁻¹| ≤ |x-y|/η^2 := by
    rw [show (x-u)⁻¹ - (y-u)⁻¹ = (y-x)/((x-u)*(y-u)) by field_simp; ring,
      abs_div, abs_mul, abs_sub_comm y x]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    rw [sq]
    exact mul_le_mul hx hy hη.le (abs_nonneg _)
  have hs : |(x-u)⁻¹ + (y-u)⁻¹| ≤ 2/η := by
    apply (abs_add_le _ _).trans
    rw [abs_inv, abs_inv, show 2/η = η⁻¹ + η⁻¹ by ring]
    exact add_le_add (inv_anti₀ hη hx) (inv_anti₀ hη hy)
  rw [← inv_pow, ← inv_pow, sq_sub_sq, abs_mul]
  exact (mul_le_mul hs hd (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem exterior_separation {u : ℝ} (hv : η ≤ ovalLineDist K (t,x))
    (hu : u ∈ lineProjection t '' K) : η ≤ |x-u| := by
  rw [← Real.dist_eq]
  exact hv.trans (Metric.infDist_le_dist_of_mem hu)

private theorem chord_absent (hu : x ∉ lineProjection t '' K) :
    volume.real {p | ray t x p ∈ K} = 0 := by
  have he : {p | ray t x p ∈ K} = ∅ := Set.eq_empty_of_forall_notMem
    (fun p hp => hu ⟨ray t x p, hp, lineProjection_ray t x p⟩)
  rw [he, measureReal_empty]

private theorem outside_projection (hη : 0 < η) (hv : η ≤ ovalLineDist K (t,x)) :
    x ∉ lineProjection t '' K := by
  intro hx
  exact (hη.trans_le hv).ne' (Metric.infDist_zero_of_mem hx)

/-- No derivative of the chord is needed, and the two points may lie on
opposite sides of the projection. -/
theorem exteriorBeta_lipschitz (hk : IsCompact K) (hη : 0 < η)
    (hx : η ≤ ovalLineDist K (t,x)) (hy : η ≤ ovalLineDist K (t,y)) :
    |exteriorBeta K t x - exteriorBeta K t y| ≤
      (volume.real K / (π * η^3)) * |x-y| := by
  let L := fun u : ℝ => volume.real {p | ray t u p ∈ K}
  obtain ⟨hL,he⟩ := chord_length_mass hk t
  have hi := exterior_chord_integrable hk (outside_projection hη hx)
  have hj := exterior_chord_integrable hk (outside_projection hη hy)
  have hm : |∫ u, (L u / (x-u)^2 - L u / (y-u)^2)| ≤
      ∫ u, L u * ((2/η^3)*|x-y|) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hL.mul_const _)
    filter_upwards with u
    by_cases hu : u ∈ lineProjection t '' K
    · rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ L u from measureReal_nonneg)]
      exact mul_le_mul_of_nonneg_left
        (kernel_lipschitz hη (exterior_separation hx hu) (exterior_separation hy hu))
        measureReal_nonneg
    · simp [L, chord_absent hu]
  rw [integral_mul_const, show (∫ u, L u) = volume.real K from he] at hm
  rw [exteriorBeta, exteriorBeta, add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub hi hj,
    abs_mul, abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq (by ring)

theorem exteriorBeta_separated_bound (hk : IsCompact K) (hη : 0 < η)
    (hx : η ≤ ovalLineDist K (t,x)) :
    exteriorBeta K t x ≤ 1 + volume.real K / (2*π * η^2) := by
  obtain ⟨hL,he⟩ := chord_length_mass hk t
  have hi := exterior_chord_integrable hk (outside_projection hη hx)
  have hm := integral_mono hi (hL.div_const (η^2)) (by
    intro u
    by_cases hu : u ∈ lineProjection t '' K
    · apply div_le_div_of_nonneg_left measureReal_nonneg (by positivity)
      rw [← sq_abs (x-u)]
      exact pow_le_pow_left₀ hη.le (exterior_separation hx hu) 2
    · simp [chord_absent hu])
  rw [integral_div, he] at hm
  rw [exteriorBeta]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq
    (by ring))

#print axioms exteriorBeta_lipschitz
#print axioms exteriorBeta_separated_bound

/-- A profile only needs regularity where the cutoff can be nonzero. -/
private theorem cut_product_lipschitz {S : Set ℝ} {f g : ℝ → ℝ} {L A B : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ 1) (hfl : ∀ x y, |f x - f y| ≤ L * |x-y|)
    (hz : ∀ x, x ∉ S → f x = 0)
    (hg : ∀ x ∈ S, |g x| ≤ A)
    (hgl : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ B * |x-y|) (x y : ℝ) :
    |f x * g x - f y * g y| ≤ (L*A + B) * |x-y| := by
  have edge (a b : ℝ) (ha : a ∈ S) (hb : b ∉ S) :
      |f a * g a - f b * g b| ≤ (L*A + B) * |a-b| := by
    have hf' := hfl a b
    rw [hz b hb,sub_zero] at hf'
    rw [hz b hb,zero_mul,sub_zero,abs_mul, mul_comm L A, add_mul, mul_assoc A]
    exact (mul_le_mul hf' (hg a ha) (abs_nonneg _) (by positivity)).trans
      (by rw [mul_comm _ A]; exact le_add_of_nonneg_right (by positivity))
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [show f x * g x - f y * g y = (f x-f y)*g x + f y*(g x-g y) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, add_mul, mul_right_comm L A]
      exact add_le_add (mul_le_mul (hfl x y) (hg x hx) (abs_nonneg _) (by positivity))
        ((mul_le_of_le_one_left (abs_nonneg _) (hf y)).trans (hgl x hx y hy))
    · exact edge x y hx hy
  · by_cases hy : y ∈ S
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact edge y x hy hx
    · rw [hz x hx, hz y hy, zero_mul, zero_mul, sub_zero, abs_zero]
      positivity

private theorem cutoff_constant_tail {f : ℝ → ℝ} {r c : ℝ}
    (hr : 0 ≤ r) (hf : ContDiff ℝ 1 f) (ht : ∀ x, r ≤ x → f x = c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y →
      |f x - f y| ≤ L * |x-y| := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := r)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hp := (norm_nonneg _).trans (hL 0 (left_mem_Icc.mpr hr))
  have he (x : ℝ) : f x = f (min x r) := by
    rcases le_total x r with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, ht x h, ht r le_rfl]
  have hs (x : ℝ) (hx : 0 ≤ x) : min x r ∈ Icc (0:ℝ) r :=
    ⟨le_min hx hr,min_le_right _ _⟩
  refine ⟨L,hp,?_⟩
  intro x hx y hy
  have h := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf.differentiable one_ne_zero z) hL (hs y hy) (hs x hx)
  simp only [Real.norm_eq_abs] at h
  rw [he x,he y]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hp
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max x r y r

theorem ovalLineDist_lipschitz (K : Set ℂ) (t x y : ℝ) :
    |ovalLineDist K (t,x) - ovalLineDist K (t,y)| ≤ |x-y| := by
  have h₁ := ovalLineDist_le K t x y
  have h₂ := ovalLineDist_le K t y x
  rw [abs_sub_comm y x] at h₂
  rw [abs_le]
  constructor <;> linarith

#print axioms ovalLineDist_lipschitz

variable {χ ψ : ℝ → ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {A F L P r : ℝ}

theorem ovalGamma_lipschitz {a b : ℝ} {g : ℂ → ℂ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0)
    (hχL : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |χ x - χ y| ≤ L * |x-y|)
    (hb : ∀ x : ℝ, ovalLineDist K (t,x) ≤ r → ‖interiorF g a b x‖ ≤ A)
    (hl : ∀ x y : ℝ, ovalLineDist K (t,x) ≤ r → ovalLineDist K (t,y) ≤ r →
      ‖interiorF g a b x - interiorF g a b y‖ ≤ F * |x-y|) (x y : ℝ) :
    |ovalGamma K t a b g χ x - ovalGamma K t a b g χ y| ≤ (L*A + F) * |x-y| := by
  let v := fun s => ovalLineDist K (t,s)
  have hv (s : ℝ) : 0 ≤ v s := Metric.infDist_nonneg
  apply cut_product_lipschitz (S := {s | v s ≤ r}) (f := fun s => χ (v s))
    (g := fun s : ℝ => (interiorF g a b s).re) hL hA hF _ _ _ _ _ x y
  · intro s
    rw [abs_of_nonneg (hχ _).1]
    exact (hχ _).2
  · intro s q
    exact (hχL _ (hv s) _ (hv q)).trans
      (mul_le_mul_of_nonneg_left (ovalLineDist_lipschitz K t s q) hL)
  · exact fun s hs => hcut _ (le_of_not_ge hs)
  · exact fun s hs => (Complex.abs_re_le_norm _).trans (hb s hs)
  · intro s hs q hq
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hl s q hs hq)

private theorem ovalAlpha_separated_bound (hk : IsCompact K) (hη : 0 < η)
    {a b : ℝ} {g : ℂ → ℂ}
    (hγ : |ovalGamma K t a b g χ x| ≤ A) (hx : η ≤ ovalLineDist K (t,x)) :
    |ovalAlpha K t a b g χ x - 1/4| ≤ 1 + volume.real K / (2*π*η^2) + A := by
  have hu := exteriorBeta_separated_bound hk hη hx
  have hl := exteriorBeta_ge_one K t x
  change η ≤ Metric.infDist x (lineProjection t '' K) at hx
  rw [ovalAlpha, ite_eq_right (hη.trans_le hx).ne', abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hγ
  constructor <;> linarith

/-- Explicit uniform bound for the variation of the trimmed symbol. -/
def ovalTrimLip (K : Set ℂ) (η A F L P : ℝ) : ℝ :=
  (P / η) * (1 + volume.real K / (2*π*η^2) + A) +
    (volume.real K / (π*η^3) + (L*A + F))

theorem ovalTrimLip_nonneg (K : Set ℂ) (hη : 0 < η)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 ≤ L) (hP : 0 ≤ P) :
    0 ≤ ovalTrimLip K η A F L P := by
  have hk : 0 ≤ volume.real K := measureReal_nonneg
  unfold ovalTrimLip
  positivity

theorem ovalTrimSymbol_lipschitz_of_bounds (hk : IsCompact K) (hη : 0 < η)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0)
    (hχL : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |χ x - χ y| ≤ L * |x-y|)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (hψL : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |ψ x - ψ y| ≤ P * |x-y|)
    (hb : ∀ t x : ℝ, ovalLineDist K (t,x) ≤ r → ‖interiorF (G t) (l t) (u t) x‖ ≤ A)
    (hl : ∀ t x y : ℝ, ovalLineDist K (t,x) ≤ r → ovalLineDist K (t,y) ≤ r →
      ‖interiorF (G t) (l t) (u t) x - interiorF (G t) (l t) (u t) y‖ ≤ F * |x-y|)
    (t x y : ℝ) :
    |ovalTrimSymbol K l u G χ ψ η (t,x) - ovalTrimSymbol K l u G χ ψ η (t,y)| ≤
      ovalTrimLip K η A F L P * |x-y| := by
  let v := fun s => ovalLineDist K (t,s)
  have hv (s : ℝ) : 0 ≤ v s := Metric.infDist_nonneg
  have hvη (s : ℝ) : 0 ≤ v s / η := div_nonneg (hv s) hη.le
  have harea : 0 ≤ volume.real K := measureReal_nonneg
  apply cut_product_lipschitz (S := {s | η ≤ v s}) (f := fun s => ψ (v s / η))
    (g := fun s => ovalFamilyAlpha K l u G χ (t,s) - 1/4)
    (L := P/η) (A := 1 + volume.real K / (2*π*η^2) + A)
    (B := volume.real K / (π*η^3) + (L*A + F))
    (by positivity) (by positivity) (by positivity) _ _ _ _ _ x y
  · intro s
    rw [abs_of_nonneg (hψ _).1]
    exact (hψ _).2
  · intro s q
    apply (hψL _ (hvη s) _ (hvη q)).trans
    rw [← sub_div,abs_div,abs_of_pos hη, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ovalLineDist_lipschitz K t s q) hP) hη.le
  · exact fun s hs => hz _ ((div_le_one hη).mpr (le_of_not_ge hs))
  · intro s hs
    have hγ : |ovalGamma K t (l t) (u t) (G t) χ s| ≤ A :=
      ovalGamma_bound (ρ := r/3) hA (by linarith) hχ
        (fun w hw => hcut w (by linarith)) (hb t) s
    exact ovalAlpha_separated_bound hk hη hγ hs
  · intro s hs q hq
    have hs' : 0 < Metric.infDist s (lineProjection t '' K) := hη.trans_le hs
    have hq' : 0 < Metric.infDist q (lineProjection t '' K) := hη.trans_le hq
    rw [sub_sub_sub_cancel_right,ovalFamilyAlpha,ovalFamilyAlpha,ovalAlpha,ovalAlpha,
      ite_eq_right hs'.ne', ite_eq_right hq'.ne', sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (exteriorBeta_lipschitz hk hη hs hq)
      (ovalGamma_lipschitz hA hF hL hχ hcut hχL (hb t) (hl t) s q))

#print axioms ovalGamma_lipschitz
#print axioms ovalTrimSymbol_lipschitz_of_bounds

/-- Smooth cutoff data give a common constant in all directions. Only the
continued factor needs a uniform spatial Lipschitz bound on the collar. -/
theorem ovalTrimSymbol_lipschitz (hk : IsCompact K) (hη : 0 < η)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0) (hcχ : ContDiff ℝ 1 χ)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (hone : ∀ v, 2 ≤ v → ψ v = 1) (hcψ : ContDiff ℝ 1 ψ)
    (hb : ∀ t x : ℝ, ovalLineDist K (t,x) ≤ r → ‖interiorF (G t) (l t) (u t) x‖ ≤ A)
    (hl : ∀ t x y : ℝ, ovalLineDist K (t,x) ≤ r → ovalLineDist K (t,y) ≤ r →
      ‖interiorF (G t) (l t) (u t) x - interiorF (G t) (l t) (u t) y‖ ≤ F * |x-y|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x y : ℝ,
      |ovalTrimSymbol K l u G χ ψ η (t,x) - ovalTrimSymbol K l u G χ ψ η (t,y)| ≤
        B * |x-y| := by
  obtain ⟨L,hL,hχL⟩ := cutoff_constant_tail hr hcχ hcut
  obtain ⟨P,hP,hψP⟩ := cutoff_constant_tail (by norm_num : (0:ℝ) ≤ 2) hcψ hone
  exact ⟨ovalTrimLip K η A F L P, ovalTrimLip_nonneg K hη hA hF hL hP,
    ovalTrimSymbol_lipschitz_of_bounds hk hη hA hF hL hP hχ hcut hχL hψ hz hψP hb hl⟩

/-- The separation and one-sided estimates used in the Gaussian charge are
simultaneous for all angles and independent of h. -/
theorem ovalTrimSymbol_scale (hk : IsCompact K) (hη : 0 < η)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0) (hcχ : ContDiff ℝ 1 χ)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (hone : ∀ v, 2 ≤ v → ψ v = 1) (hcψ : ContDiff ℝ 1 ψ)
    (hb : ∀ t x : ℝ, ovalLineDist K (t,x) ≤ r → ‖interiorF (G t) (l t) (u t) x‖ ≤ A)
    (hl : ∀ t x y : ℝ, ovalLineDist K (t,x) ≤ r → ovalLineDist K (t,y) ≤ r →
      ‖interiorF (G t) (l t) (u t) x - interiorF (G t) (l t) (u t) y‖ ≤ F * |x-y|) :
    ∃ d B : ℝ, 0 < d ∧ 2*d ≤ η ∧ 0 ≤ B ∧ B*d ≤ 1/4 ∧
      (∀ t x y : ℝ, ovalLineDist K (t,y) ≤ ovalLineDist K (t,x) + |x-y|) ∧
      (∀ t x y : ℝ, ovalTrimSymbol K l u G χ ψ η (t,y) ≤
        ovalTrimSymbol K l u G χ ψ η (t,x) + B * |x-y|) := by
  obtain ⟨B,hB,hbound⟩ := ovalTrimSymbol_lipschitz hk hη hr hA hF hχ hcut hcχ hψ hz hone hcψ hb hl
  let d := min (η/2) ((1/4)/(B+1))
  have hd : 0 < d := by unfold d; positivity
  have hdη : 2*d ≤ η := by linarith [show d ≤ η/2 from min_le_left _ _]
  have hsmall : B*d ≤ 1/4 := by
    have hm : d ≤ (1/4)/(B+1) := min_le_right _ _
    linarith only [hd, (le_div_iff₀ (by positivity : 0 < B+1)).mp hm]
  refine ⟨d,B,hd,hdη,hB,hsmall,ovalLineDist_le K,?_⟩
  intro t x y
  linarith only [(abs_le.mp (hbound t x y)).1]

#print axioms ovalTrimSymbol_lipschitz
#print axioms ovalTrimSymbol_scale

private theorem ovalLineDist_expanded {a b : ℝ} (hp : lineProjection t '' K = Icc a b)
    (hab : a < b) (h : ovalLineDist K (t,x) ≤ r) : x ∈ Icc (a-r) (b+r) := by
  change Metric.infDist x (lineProjection t '' K) ≤ r at h
  rw [hp] at h
  obtain ⟨w,hw,he⟩ := isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.mpr hab.le) x
  rw [he, Real.dist_eq,abs_le] at h
  exact ⟨by linarith [h.1,hw.1], by linarith [h.2,hw.2]⟩

/-- Uniform boundedness on complex discs centred on the expanded projection
gives the spatial Lipschitz input for the actual continuation by Cauchy.
Each direction may use its own convex analytic chart. -/
theorem ovalInteriorF_collar_lipschitz {a b δ : ℝ} {g : ℂ → ℂ} {V : Set ℂ}
    (hp : lineProjection t '' K = Icc a b) (hab : a < b)
    (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a:ℂ) ∈ V) (hb : (b:ℂ) ∈ V) (hδ : 0 < δ)
    (hc : ∀ s : ℝ, s ∈ Icc (a-r) (b+r) → Metric.closedBall (s:ℂ) δ ⊆ V)
    (hm : ∀ s : ℝ, s ∈ Icc (a-r) (b+r) →
      ∀ z ∈ Metric.closedBall (s:ℂ) δ, ‖interiorF g a b z‖ ≤ A)
    (hx : ovalLineDist K (t,x) ≤ r) (hy : ovalLineDist K (t,y) ≤ r) :
    ‖interiorF g a b x - interiorF g a b y‖ ≤ (A/δ) * |x-y| := by
  let S := Complex.ofReal '' Icc (a-r) (b+r)
  have hs : Convex ℝ S :=
    (convex_Icc (a-r) (b+r)).linear_image Complex.ofRealCLM.toLinearMap
  have hin (s : ℝ) (h : ovalLineDist K (t,s) ≤ r) : (s:ℂ) ∈ S :=
    mem_image_of_mem _ (ovalLineDist_expanded hp hab h)
  have han : AnalyticOnNhd ℂ (interiorF g a b) V := fun z hz =>
    analyticAt_const.sub ((halfHilbert_slice hV ho ha hb hg z hz).deriv)
  have hd : ∀ z ∈ S, DifferentiableAt ℂ (interiorF g a b) z := by
    rintro _ ⟨s,hs',rfl⟩
    exact (han _ (hc s hs' (Metric.mem_closedBall_self hδ.le))).differentiableAt
  have hd' : ∀ z ∈ S, ‖deriv (interiorF g a b) z‖ ≤ A/δ := by
    rintro _ ⟨s,hs',rfl⟩
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (han.differentiableOn.diffContOnCl_ball (hc s hs'))
    exact fun z hz => hm s hs' z (Metric.sphere_subset_closedBall hz)
  have he := hs.norm_image_sub_le_of_norm_deriv_le hd hd' (hin y hy) (hin x hx)
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he

#print axioms ovalInteriorF_collar_lipschitz

/-- Specialization of the Gaussian comparison inputs to a family of
bounded analytic chord continuations with a uniform disc radius. -/
theorem ovalTrimSymbol_scale_of_discs {δ : ℝ} (hk : IsCompact K)
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t)) (hw : ∀ t, l t < u t)
    (hη : 0 < η) (hr : 0 ≤ r) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0) (hcχ : ContDiff ℝ 1 χ)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (hone : ∀ v, 2 ≤ v → ψ v = 1) (hcψ : ContDiff ℝ 1 ψ)
    (hchart : ∀ t, ∃ V : Set ℂ, Convex ℝ V ∧ IsOpen V ∧ AnalyticOnNhd ℂ (G t) V ∧
      (l t : ℂ) ∈ V ∧ (u t : ℂ) ∈ V ∧
      ∀ s : ℝ, s ∈ Icc (l t-r) (u t+r) → Metric.closedBall (s:ℂ) δ ⊆ V)
    (hm : ∀ t, ∀ s : ℝ, s ∈ Icc (l t-r) (u t+r) →
      ∀ z ∈ Metric.closedBall (s:ℂ) δ, ‖interiorF (G t) (l t) (u t) z‖ ≤ A) :
    ∃ d B : ℝ, 0 < d ∧ 2*d ≤ η ∧ 0 ≤ B ∧ B*d ≤ 1/4 ∧
      (∀ t x y : ℝ, ovalLineDist K (t,y) ≤ ovalLineDist K (t,x) + |x-y|) ∧
      (∀ t x y : ℝ, ovalTrimSymbol K l u G χ ψ η (t,y) ≤
        ovalTrimSymbol K l u G χ ψ η (t,x) + B * |x-y|) := by
  apply ovalTrimSymbol_scale hk hη hr hA (div_nonneg hA hδ.le) hχ hcut hcχ hψ hz hone hcψ
  · intro t x hx
    exact hm t x (ovalLineDist_expanded (hp t) (hw t) hx) _ (Metric.mem_closedBall_self hδ.le)
  · intro t x y hx hy
    obtain ⟨V,hV,ho,hg,ha,hb,hc⟩ := hchart t
    exact ovalInteriorF_collar_lipschitz (hp t) (hw t) hV ho hg ha hb hδ hc (hm t) hx hy

#print axioms ovalTrimSymbol_scale_of_discs

end Wigner.Fock
