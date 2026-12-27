module
public import Mathlib.Tactic.LinearCombination
public import CircleProjection
public import AngularGain
public import RateGrid

@[expose] public section

/-! Localization of a large Mehler weight by comparison at neighboring tilts. -/
noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology Wigner.Strip

variable {t s x y ε p q d : ℝ}

theorem weight_support (t s : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    ∀ᶠ R : ℝ in atTop, ∀ i : ℕ × ℕ,
      exp (-2*(tiltAction t s+d)*R^2) < tiltWeight t s R i →
      (tiltAction p q - tiltAction t s - 2*d)*R^2 ≤ (p-t)*i.1+(q-s)*i.2 := by
  have he := grid_exponential (show (0:ℝ)<2*d by positivity) zero_lt_one (normalizer p q)
  filter_upwards [he] with R hR
  rw [zero_mul,exp_zero,mul_one,one_mul] at hR
  intro i hi
  have hu := tiltWeight_le hp hq R i
  rw [tiltWeight_shift t s] at hu
  have hlt := ((mul_lt_mul_of_pos_left hi
    (exp_pos (-2*((p-t)*i.1+(q-s)*i.2)))).trans_le hu).trans
      (mul_lt_mul_of_pos_right hR (exp_pos _))
  rw [←exp_add,←exp_add,exp_lt_exp] at hlt
  linarith only [hlt]

private theorem localize_one {f : ℝ → ℝ} (ht : 0 < t) (hx : HasDerivAt f x t)
    (hε : 0 < ε) (n : ℕ × ℕ → ℝ) (large : ℝ → ℝ → ℕ × ℕ → Prop)
    (hs : ∀ u : ℝ, 0 < u → ∀ d : ℝ, 0 < d → ∀ᶠ R : ℝ in atTop,
      ∀ i, large d R i → (f u - f t - 2*d)*R^2 ≤ (u-t)*n i) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop, ∀ i, large d R i →
      |n i-x*R^2| ≤ ε*R^2 := by
  obtain ⟨hleft,hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hx
  have hv : ∀ᶠ v : ℝ in 𝓝[<] t, 0 < v ∧ v < t ∧ (f v - f t)/(v-t) < x+ε := by
    rw [slope_fun_def_field] at hleft
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),self_mem_nhdsWithin,
      hleft.eventually (gt_mem_nhds (lt_add_of_pos_right x hε))]
      with v h h' h'' using ⟨h,h',h''⟩
  have hu : ∀ᶠ u : ℝ in 𝓝[>] t, t < u ∧ x-ε < (f u - f t)/(u-t) := by
    rw [slope_fun_def_field] at hright
    filter_upwards [self_mem_nhdsWithin,hright.eventually (lt_mem_nhds (sub_lt_self x hε))]
      with u h h' using ⟨h,h'⟩
  obtain ⟨v,hv0,hv,hv'⟩ := hv.exists
  obtain ⟨u,hu,hu'⟩ := hu.exists
  have hlo := (lt_div_iff₀ (sub_pos.mpr hu)).mp hu'
  have hhi := (div_lt_iff_of_neg (sub_neg.mpr hv)).mp hv'
  have he (w a : ℝ) (h : a*(w-t) < f w - f t) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, a*(w-t) ≤ f w - f t - 2*d := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show 0 < (f w-f t-a*(w-t))/2 by linarith only [h]))] with d hd
    change d < (f w-f t-a*(w-t))/2 at hd
    linarith only [hd]
  filter_upwards [self_mem_nhdsWithin,he _ _ hlo,he _ _ hhi] with d hd hu' hv'
  filter_upwards [hs u (ht.trans hu) d hd,hs v hv0 d hd] with R h1 h2
  intro i hi
  have hu'' := (mul_le_mul_of_nonneg_right hu' (sq_nonneg R)).trans (h1 i hi)
  have hv'' := (mul_le_mul_of_nonneg_right hv' (sq_nonneg R)).trans (h2 i hi)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
    linarith only [hu'']
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
    linarith only [hv'']

theorem weight_localization (ht : 0 < t) (hs : 0 < s)
    (hx : HasDerivAt (fun u => tiltAction u s) x t)
    (hy : HasDerivAt (fun u => tiltAction t u) y s)
    (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop, ∀ i : ℕ × ℕ,
      exp (-2*(tiltAction t s+d)*R^2) < tiltWeight t s R i →
      |(i.1:ℝ)-x*R^2| ≤ ε*R^2 ∧ |(i.2:ℝ)-y*R^2| ≤ ε*R^2 := by
  let large := fun d R i => exp (-2*(tiltAction t s+d)*R^2) < tiltWeight t s R i
  have h₁ := localize_one ht hx hε (fun i => (i.1:ℝ)) large (by
    intro u hu d hd
    simpa only [sub_self,zero_mul,add_zero,large] using weight_support t s hu hs hd)
  have h₂ := localize_one hs hy hε (fun i => (i.2:ℝ)) large (by
    intro u hu d hd
    simpa only [sub_self,zero_mul,zero_add,large] using weight_support t s ht hu hd)
  filter_upwards [h₁,h₂] with d h₁' h₂'
  filter_upwards [h₁',h₂'] with R h₁'' h₂''
  exact fun i h => ⟨h₁'' i h,h₂'' i h⟩

/-- A physical matrix entry at any sufficiently large radius, localized
simultaneously in both indices. The loss ε is arbitrary and fixed. -/
theorem large_cross_entry (ht : 0 < t) (hs : 0 < s)
    (hx : HasDerivAt (fun u => tiltAction u s) x t)
    (hy : HasDerivAt (fun u => tiltAction t u) y s)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ j m : ℕ, |(j:ℝ)-x*R^2| ≤ ε*R^2 ∧
      |(m:ℝ)-y*R^2| ≤ ε*R^2 ∧
      exp (-(tiltAction t s+ε)*R^2+t*j+s*m) ≤ ‖cross 1 R j m‖ := by
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
      with d ha hb using ⟨ha,hb⟩
  obtain ⟨d,⟨hd0,hd'⟩,hloc⟩ := (hd.and (weight_localization ht hs hx hy hε)).exists
  filter_upwards [exists_large_weight ht hs hd0,hloc] with R hlarge hR
  obtain ⟨i,hi⟩ := hlarge
  obtain ⟨hj,hm⟩ := hR i hi
  refine ⟨i.1,i.2,hj,hm,?_⟩
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by norm_num) (norm_nonneg _)
  unfold tiltWeight at hi
  apply le_of_mul_le_mul_left _ (exp_pos (-2*(t*i.1+s*i.2)))
  refine le_trans ?_ hi.le
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hd'.le (sq_nonneg R)]

#print axioms weight_support
#print axioms weight_localization
#print axioms large_cross_entry
end Wigner.Fock.Rate
end

/-!
Parity for the sharpness witnesses. A nearest-neighbor identity on the
Hermite coefficients moves any odd total degree to an adjacent even
degree while losing only a bounded factor at the relevant energies.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real MeasureTheory
open scoped ComplexConjugate

theorem column_neighbor (w : ℂ) (n m : ℕ) :
    w * coeff (column w m) (n+1) =
      coeff (column w (m+1)) (n+1) + coeff (column w m) n := by
  rw [←project_coeff (column_entire _ _),←project_coeff (column_entire _ _),
    ←project_coeff (column_entire _ _),←project_mul]
  have hi (n m : ℕ) : CircleIntegrable (fun z => conj z ^ n * column w m z) 0 1 :=
    ((Complex.conjCLE.continuous.pow n).mul (column_entire w m).continuous).continuousOn.circleIntegrable
      zero_le_one
  unfold project
  rw [←circleAverage_fun_add (hi (n+1) (m+1)) (hi n m)]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
  have he : z * conj z = 1 := by rw [Complex.mul_conj',hn];simp
  dsimp only
  unfold column
  rw [pow_succ (conj z) n,pow_succ (w-z) m]
  linear_combination (conj z^n * Complex.exp (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + conj w * z) *
    (w-z)^m) * he

theorem sqrt_fact (n : ℕ) :
    √((n+1).factorial : ℝ) = √((n:ℝ)+1)*√(n.factorial:ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.sqrt_mul (by positivity)]

theorem cross_neighbor (z : ℂ) (n m : ℕ) :
    phase 1 z * cross 1 z (n+1) m =
      (√((m:ℝ)+1):ℂ) * cross 1 z (n+1) (m+1) +
      (√((n:ℝ)+1):ℂ) * cross 1 z n m := by
  have hw := column_neighbor (phase 1 z) n m
  simp only [cross,sqrt_fact,mul_one,Complex.ofReal_div,Complex.ofReal_mul]
  have hm : (√((m:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hm' : (√(m.factorial:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [mul_left_comm (phase 1 z),hw]
  field_simp

private theorem cross_neighbor_bound {R B : ℝ} (hR : 0 < R) (n m : ℕ)
    (hn : (n:ℝ)+1 ≤ B*R^2) (hm : (m:ℝ)+1 ≤ B*R^2) :
    ‖cross 1 R (n+1) m‖ ≤ 2*√B * max ‖cross 1 R (n+1) (m+1)‖ ‖cross 1 R n m‖ := by
  have hh := norm_add_le ((√((m:ℝ)+1):ℂ) * cross 1 R (n+1) (m+1))
    ((√((n:ℝ)+1):ℂ) * cross 1 R n m)
  rw [←cross_neighbor,norm_mul,norm_mul,norm_mul,phase,div_one,norm_mul] at hh
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,abs_of_nonneg (sqrt_nonneg _)] at hh
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((show (0:ℝ) ≤ n+1 by positivity).trans hn) (sq_pos_of_pos hR)
  have hn' := Real.sqrt_le_sqrt hn
  have hm' := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hB,Real.sqrt_sq hR.le] at hn' hm'
  apply le_of_mul_le_mul_left _ hR
  have h2 : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
  refine (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hR.le h2)
    (norm_nonneg _)).trans (hh.trans ?_)
  have h1 := mul_le_mul hm' (le_max_left ‖cross 1 R (n+1) (m+1)‖ ‖cross 1 R n m‖)
    (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul hn' (le_max_right ‖cross 1 R (n+1) (m+1)‖ ‖cross 1 R n m‖)
    (norm_nonneg _) (by positivity)
  linarith only [h1,h3]

theorem even_neighbor {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R) (n m : ℕ)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ B*R^2) (hm : (m:ℝ)+1 ≤ B*R^2) :
    ∃ j k : ℕ, Even (j+k) ∧ |(j:ℝ)-n| ≤ 1 ∧ |(k:ℝ)-m| ≤ 1 ∧
      ‖cross 1 R n m‖ ≤ 2*√B * ‖cross 1 R j k‖ := by
  by_cases he : Even (n+m)
  · refine ⟨n,m,he,by simp,by simp,le_mul_of_one_le_left (norm_nonneg _) ?_⟩
    linarith only [one_le_sqrt.mpr hB]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ] at hn'
  have hh := cross_neighbor_bound hR j m hn' hm
  rw [Nat.even_iff] at he
  rcases le_total ‖cross 1 R (j+1) (m+1)‖ ‖cross 1 R j m‖ with h|h
  · rw [max_eq_right h] at hh
    exact ⟨j,m,by rw [Nat.even_iff]; omega,by simp,by simp,hh⟩
  · rw [max_eq_left h] at hh
    exact ⟨j+1,m+1,by rw [Nat.even_iff]; omega,by simp,by simp,hh⟩

#print axioms cross_neighbor
#print axioms even_neighbor
end Wigner.Fock.Rate
end

/-!
A large matrix entry of even index difference, in physical units. The
arbitrarily small exponential loss absorbs the bounded change associated
with the one-step parity adjustment.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Topology Wigner.Strip
variable {t s x y ε : ℝ}

theorem large_even_cross_entry (ht : 0 < t) (hs : 0 < s) (hx0 : 0 < x)
    (hx : HasDerivAt (fun u => tiltAction u s) x t)
    (hy : HasDerivAt (fun u => tiltAction t u) y s)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ j m : ℕ, Even (j+m) ∧
      |(j:ℝ)-x*R^2| ≤ ε*R^2 ∧ |(m:ℝ)-y*R^2| ≤ ε*R^2 ∧
      exp (-(tiltAction t s+ε)*R^2+t*j+s*m) ≤ ‖cross 1 R j m‖ := by
  let d := min (ε/2) (min (x/2) 1)
  have hd : 0 < d := lt_min (half_pos hε) (lt_min (half_pos hx0) zero_lt_one)
  have hdε : d ≤ ε/2 := min_le_left _ _
  have hdx : d ≤ x/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let B := 2 + |x| + |y|
  have hB : 1 ≤ B := by unfold B;linarith only [abs_nonneg x,abs_nonneg y]
  have hB0 := zero_lt_one.trans_le hB
  have hr := (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).const_mul_atTop (half_pos hε)
  have hg := grid_exponential (half_pos hε) zero_lt_one (2*√B*exp (t+s))
  filter_upwards [large_cross_entry ht hs hx hy hd,hg,hr.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with R hlarge he hsmall hR
  obtain ⟨n,m,hn,hm,hcross⟩ := hlarge
  change 1 ≤ ε/2*R^2 at hsmall
  have hR0 := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hlow : 0 < (n:ℝ) := by
    linarith only [(abs_le.mp hn).1,mul_le_mul_of_nonneg_right hdx (sq_nonneg R),
      mul_pos hx0 (sq_pos_of_pos hR0)]
  have hn' : (n:ℝ) ≤ B * R^2 := by
    have hb : x+d ≤ B := by unfold B;linarith only [le_abs_self x,abs_nonneg y,hd1]
    linarith only [(abs_le.mp hn).2,mul_le_mul_of_nonneg_right hb (sq_nonneg R)]
  have hm' : (m:ℝ)+1 ≤ B * R^2 := by
    have hb : y+d+1 ≤ B := by unfold B;linarith only [le_abs_self y,abs_nonneg x,hd1]
    linarith only [(abs_le.mp hm).2,mul_le_mul_of_nonneg_right hb (sq_nonneg R),hR2]
  obtain ⟨j,k,hjk,hj,hk,hnew⟩ :=
    even_neighbor hB hR0 n m (by exact_mod_cast hlow) hn' hm'
  have hh := mul_le_mul_of_nonneg_right hdε (sq_nonneg R)
  refine ⟨j,k,hjk,(abs_sub_le _ (n:ℝ) _).trans ?_,(abs_sub_le _ (m:ℝ) _).trans ?_,?_⟩
  · linarith only [hj,hn,hh,hsmall]
  · linarith only [hk,hm,hh,hsmall]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*√B by positivity)
    apply le_trans _ (hcross.trans hnew)
    rw [zero_mul,exp_zero,mul_one,one_mul] at he
    have hh' := mul_le_mul_of_nonneg_right he.le
      (exp_pos (-(tiltAction t s+ε)*R^2+t*j+s*k-(t+s))).le
    rw [mul_assoc,←exp_add,←exp_add,show t+s+(-(tiltAction t s+ε)*R^2+t*j+s*k-(t+s)) =
      -(tiltAction t s+ε)*R^2+t*j+s*k by ring] at hh'
    refine hh'.trans ?_
    apply exp_le_exp.mpr
    linarith only [hh,mul_le_mul_of_nonneg_left (abs_le.mp hj).2 ht.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hk).2 hs.le]

#print axioms large_even_cross_entry
end Wigner.Fock.Rate
