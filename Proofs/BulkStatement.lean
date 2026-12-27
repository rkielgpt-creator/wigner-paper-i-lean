module
public import CommutingUniformSignedJets

@[expose] public section

/-! Supplement, Lemma 2.2. The cutoff here is arbitrary. In particular it need
not be the specific smooth bump used to construct the commuting examples. -/

noncomputable section
namespace Flandrin
open Real Set Filter Finset MeasureTheory
open scoped ContDiff Topology

/-- The signed cutoff profile, already zero on the negative half-line when
the cutoff is supported in the required band. -/
def bulkProfile (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(2*(n:ℝ)+1) * χ (t/(2*n+1)) * radial n 1 t

/-- In the unit-rate radial coordinate the signed density is exactly
the one printed in the supplement. The two signs cancel in the product. -/
theorem bulk_profile_formula (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    radial n 1 t = (-1:ℝ)^n * Real.exp (-t) * laguerre n (2*t) ∧
    bulkProfile χ n t * radial n 1 t =
      √(2*(n:ℝ)+1) * χ (t/(2*n+1)) * (radial n 1 t)^2 := by
  constructor
  · simp [radial]
  · rw [bulkProfile,sq,mul_assoc]

private theorem bulk_moment (χ : ℝ → ℝ) (hc : Continuous χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hp : ∀ x ∈ Icc (1/10:ℝ) (9/10), χ x = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    1/50 < ∫ u : ℝ in Ioi 0, χ (u/(2*(2*n+1))) * squareLagMass n u := by
  let E := 2*(n:ℝ)+1
  have hE : 3 ≤ E := by dsimp [E]; exact_mod_cast (show 3 ≤ 2*n+1 by omega)
  have ne : E ≠ 0 := by linarith
  obtain ⟨m0,m1,m2⟩ := squareLag_moments n
  have h0 : IntegrableOn (squareLagMass n) (Ioi 0) :=
    Integrable.of_integral_ne_zero (m0.trans_ne one_ne_zero)
  have h1 : IntegrableOn (fun u : ℝ => u * squareLagMass n u) (Ioi 0) :=
    Integrable.of_integral_ne_zero (m1.trans_ne (by positivity))
  have h2 : IntegrableOn (fun u : ℝ => u^2 * squareLagMass n u) (Ioi 0) :=
    Integrable.of_integral_ne_zero (m2.trans_ne (by positivity))
  let P := fun u : ℝ => (u/(2*E)-1/10)*(9/10-u/(2*E))
  have hminor (x : ℝ) : (x-1/10)*(9/10-x) ≤ χ x := by
    by_cases h : x ∈ Icc (1/10:ℝ) (9/10)
    · rw [hp _ h]; nlinarith [sq_nonneg (x-1/2)]
    refine le_trans ?_ (hb x).1
    rcases lt_or_ge x (1/10) with hx|hx
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have hx' : 9/10 < x := lt_of_not_ge fun hw => h ⟨hx,hw⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have eq (u : ℝ) : P u * squareLagMass n u =
      (-(9/100):ℝ)*squareLagMass n u + (1/(2*E))*(u*squareLagMass n u) -
      (1/(4*E^2))*(u^2*squareLagMass n u) := by
    dsimp [P]; field_simp [ne]; ring
  have hi : IntegrableOn (fun u : ℝ => P u * squareLagMass n u) (Ioi 0) := by
    simp_rw [eq]
    exact ((h0.const_mul _).add (h1.const_mul _)).sub (h2.const_mul _)
  have hP : (∫ u : ℝ in Ioi 0, P u * squareLagMass n u) = 7/200-1/(8*E^2) := by
    simp_rw [eq]
    rw [integral_sub
          (f := fun u : ℝ => (-(9/100):ℝ)*squareLagMass n u + (1/(2*E))*(u*squareLagMass n u))
          (g := fun u : ℝ => (1/(4*E^2))*(u^2*squareLagMass n u))
          ((h0.const_mul _).add (h1.const_mul _)) (h2.const_mul _),
        integral_add (f := fun u : ℝ => (-(9/100):ℝ)*squareLagMass n u)
          (g := fun u : ℝ => (1/(2*E))*(u*squareLagMass n u)) (h0.const_mul _) (h1.const_mul _)]
    simp_rw [integral_const_mul]
    rw [m0,m1,m2]
    dsimp [E] at ne ⊢
    field_simp
    ring
  have hm : IntegrableOn (fun u : ℝ => χ (u/(2*E)) * squareLagMass n u) (Ioi 0) := by
    apply h0.mono' ((hc.comp (by fun_prop : Continuous (fun u : ℝ => u/(2*E)))).aestronglyMeasurable.mul
      h0.aestronglyMeasurable)
    exact ae_of_all _ fun u => by
      change |χ (u/(2*E)) * squareLagMass n u| ≤ squareLagMass n u
      rw [abs_mul,abs_of_nonneg (hb _).1,abs_of_nonneg (squareLag_nonneg _ _)]
      exact mul_le_of_le_one_left (squareLag_nonneg _ _) (hb _).2
  refine lt_of_lt_of_le ?_ (integral_mono hi hm
    (fun u => mul_le_mul_of_nonneg_right (hminor _) (squareLag_nonneg _ _)))
  rw [hP]
  have : 1/(8*E^2) ≤ 1/72 :=
    (div_le_div_iff₀ (by positivity : 0 < 8*E^2) (by norm_num : 0 < (72:ℝ))).mpr
      (by nlinarith [sq_nonneg (E-3)])
  linarith

theorem bulk_profile_mass (χ : ℝ → ℝ) (hc : Continuous χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hp : ∀ x ∈ Icc (1/10:ℝ) (9/10), χ x = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    1/100 < ∫ t : ℝ in Ioi 0, χ (t/(2*n+1)) * (radial n 1 t)^2 := by
  let E := 2*(n:ℝ)+1
  let f := fun u : ℝ => χ (u/(2*E)) * squareLagMass n u
  have h (t : ℝ) : χ (t/E) * (radial n 1 t)^2 = f (2*t) := by
    unfold f
    rw [radial_square_lag,mul_div_mul_left t E (by norm_num : (2:ℝ) ≠ 0)]
  change 1/100 < ∫ t : ℝ in Ioi 0, χ (t/E) * (radial n 1 t)^2
  simp_rw [h]
  rw [integral_comp_mul_left_Ioi f 0 (by norm_num : 0 < (2:ℝ)),mul_zero]
  change 1/100 < (2:ℝ)⁻¹ * (∫ u : ℝ in Ioi 0, f u)
  have H : 1/50 < ∫ u : ℝ in Ioi 0, f u := bulk_moment χ hc hb hp n hn
  linarith

private theorem cutoff_deriv_bound (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20)) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 1 ≤ E → ∀ j : ℕ, j ≤ 2 →
      ∀ t : ℝ, |iteratedDeriv j (fun u : ℝ => χ (u/E)) t| ≤ C := by
  have hcomp : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨C,hC,H⟩ := hcomp.exists_bound_iteratedFDeriv hc 2
  refine ⟨C+1,by linarith,?_⟩
  intro E hE j hj t
  have hh := H j hj (E⁻¹*t)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hh
  have f : (fun u : ℝ => χ (u/E)) = fun u : ℝ => χ (E⁻¹*u) := by funext u; congr 1; ring
  rw [f, iteratedDeriv_comp_const_mul (hc.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ) ≤ ⊤))) E⁻¹]
  rw [abs_mul,abs_pow,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  have hpow : E⁻¹^j ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hE)
  exact (mul_le_mul hpow hh (abs_nonneg _) zero_le_one).trans (by linarith)

private theorem profile_smooth (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ) (n : ℕ) :
    ContDiff ℝ ∞ (bulkProfile χ n) := by
  have hv : ContDiff ℝ ∞ (fun x : ℝ => (lagP n).eval x) := (lagP n).contDiff_aeval ∞
  have hv2 : ContDiff ℝ ∞ (fun t : ℝ => (lagP n).eval (2*t)) :=
    hv.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2*t) by fun_prop)
  have hw : ContDiff ℝ ∞ (wLag n) := by unfold wLag; fun_prop
  have he : radial n 1 = wLag n := funext fun t => (wLag_actual n t).symm
  unfold bulkProfile
  rw [he]
  exact (contDiff_const.mul (hc.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t/(2*n+1))))).mul hw

private theorem profile_small_indices (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n < N → ∀ j : ℕ, j ≤ 2 →
      ∀ t : ℝ, |iteratedDeriv j (bulkProfile χ n) t| ≤ C := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun n hn => False.elim (Nat.not_lt_zero n hn)⟩
  | succ N ih =>
    obtain ⟨C,hC,hprev⟩ := ih
    let E := 2*(N:ℝ)+1
    have hp : 0 < E := by dsimp [E]; positivity
    have hcomp : HasCompactSupport (bulkProfile χ N) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := E))
      intro t ht
      have hn : χ (t/E) ≠ 0 := by
        intro he
        apply ht
        change √E * χ (t/E) * radial N 1 t = 0
        rw [he,mul_zero,zero_mul]
      have hh : t/E ∈ Icc (1/20:ℝ) (19/20) := hs hn
      constructor
      · linarith [(le_div_iff₀ hp).mp hh.1]
      · linarith [(div_le_iff₀ hp).mp hh.2]
    obtain ⟨D,_,hD⟩ := hcomp.exists_bound_iteratedFDeriv (profile_smooth χ hc N) 2
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro n hn j hj t
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|rfl
    · exact (hprev n h j hj t).trans (le_max_left _ _)
    · have hh := hD j hj t
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hh
      exact hh.trans (le_max_right _ _)

theorem bulk_profile_derivatives (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ, j ≤ 2 →
      ∀ t : ℝ, |iteratedDeriv j (bulkProfile χ n) t| ≤ K := by
  obtain ⟨C,hC,HC⟩ := cutoff_deriv_bound χ hc hs
  obtain ⟨D,hD,HD⟩ := profile_small_indices χ hc hs 20
  refine ⟨7560*C+D, by positivity, ?_⟩
  intro n j hj t
  by_cases hE : 40 ≤ 2*(n:ℝ)+1
  case neg =>
    have hn : n < 20 := by exact_mod_cast (show (n:ℝ) < 20 by linarith)
    exact (HD n hn j hj t).trans (by linarith)
  let E := 2*(n:ℝ)+1
  change 40 ≤ E at hE
  let U := fun t : ℝ => χ (t/E)
  let V := fun t : ℝ => √E * wLag n t
  have hU : ContDiff ℝ ∞ U := hc.comp (show ContDiff ℝ ∞ (fun x : ℝ => x/E) by fun_prop)
  have hv : ContDiff ℝ ∞ (fun x : ℝ => (lagP n).eval x) := (lagP n).contDiff_aeval ∞
  have hv2 : ContDiff ℝ ∞ (fun t : ℝ => (lagP n).eval (2*t)) :=
    hv.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2*t) by fun_prop)
  have hV : ContDiff ℝ ∞ V := by dsimp only [V,wLag]; fun_prop
  have he : bulkProfile χ n = U*V := by
    funext u
    change _ = χ (u/E) * (√E * wLag n u)
    rw [wLag_actual]
    unfold bulkProfile
    dsimp [E]
    ring
  rw [he]
  by_cases hb : t/E ∈ Icc (1/20:ℝ) (19/20)
  · rw [iteratedDeriv_mul
      (hU.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ) ≤ ⊤))).contDiffAt
      (hV.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ) ≤ ⊤))).contDiffAt]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _i ∈ range (j+1), (4*C*630))
    · apply sum_le_sum
      intro i hi
      have h1 : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hn : (j.choose i:ℝ) ≤ 4 := by
        have h2 : 2^j ≤ 4 := by interval_cases j <;> decide
        exact_mod_cast (Nat.choose_le_two_pow j i).trans h2
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul hn (HC E (by linarith) i (h1.trans hj) t) (abs_nonneg _)
        (by norm_num)) (weighted_mode_jet_in_band n hE hb (j-i) (by omega)) (abs_nonneg _)
        (by positivity)
    · simp only [sum_const,card_range,nsmul_eq_mul]
      have hcast : (j:ℝ) ≤ 2 := by exact_mod_cast hj
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hC.le]
  · have ht : ∀ᶠ v in 𝓝 t, v/E ∉ Icc (1/20:ℝ) (19/20) :=
      (isClosed_Icc.preimage (by fun_prop : Continuous (fun v : ℝ => v/E))).isOpen_compl.mem_nhds hb
    have ev : U*V =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [ht] with v hv'
      have hz : χ (v/E) = 0 := by by_contra hn; exact hv' (hs hn)
      change χ (v/E) * V v = 0
      rw [hz,zero_mul]
    rw [ev.iteratedDeriv_eq j]
    simp; positivity

/-- Both assertions of Supplement Lemma 2.2, uniformly for all positive
indices, with the specified zero extension and an arbitrary admissible cutoff. -/
theorem commuting_bulk_lemma (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20))
    (hp : ∀ x ∈ Icc (1/10:ℝ) (9/10), χ x = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      1/100 ≤ (∫ t : ℝ in Ioi 0, χ (t/(2*n+1)) * (radial n 1 t)^2) ∧
      (∀ t : ℝ, t < 0 → bulkProfile χ n t = 0) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ t : ℝ, |iteratedDeriv j (bulkProfile χ n) t| ≤ K := by
  obtain ⟨K,hK,h⟩ := bulk_profile_derivatives χ hc hs
  refine ⟨K,hK,fun n hn => ⟨(bulk_profile_mass χ hc.continuous hb hp n hn).le,?_,h n⟩⟩
  intro t ht
  have hz : χ (t/(2*n+1)) = 0 := by
    by_contra hne
    have h' : t/(2*n+1) ∈ Icc (1/20:ℝ) (19/20) := hs hne
    linarith [h'.1,div_neg_of_neg_of_pos ht (by positivity : 0 < 2*(n:ℝ)+1)]
  simp [bulkProfile,hz]

#print axioms bulk_profile_formula
#print axioms bulk_profile_mass
#print axioms bulk_profile_derivatives
#print axioms commuting_bulk_lemma
end Flandrin
