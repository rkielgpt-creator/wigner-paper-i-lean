module
public import FixedCountSublevel

@[expose] public section

/-! # Uniform control of the Euler derivatives along every ray -/
noncomputable section
namespace Flandrin.FixedCount.Radial
open WignerPaperIFixedEuler Set

variable {ρ : Type*} [Fintype ρ]

def jetBound (J : ℕ) : ℝ := 8 * ((J:ℝ)+3) * (4*((J:ℝ)+5))^(J+1)

theorem jetBound_pos (J : ℕ) : 0 < jetBound J := by unfold jetBound;positivity

theorem q_node_bound {k J : ℕ} (hk : k ≤ J+1) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(q k).eval x| ≤ jetBound J / 2 := by
  have hd := (q_degree_and_top k).1
  let A := 4*((J:ℝ)+5)
  have ha : 1 ≤ A := by unfold A; linarith [(Nat.cast_nonneg (α:=ℝ) J)]
  have hcoef (i : ℕ) : |(q k).coeff i| ≤ 4*A^(J+1) := by
    apply (q_coeffBound (J+1) k hk i).trans
    rw [Nat.cast_add,Nat.cast_one,add_assoc]
    norm_num
    exact pow_le_pow_right₀ ha hk
  rw [Polynomial.eval_eq_sum_range x]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range ((q k).natDegree+1), 4*A^(J+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_pow,abs_of_nonneg hx]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx')).trans (hcoef i)
    _ = ((k:ℝ)+2) * (4*A^(J+1)) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul, hd]
      push_cast;ring
    _ ≤ ((J:ℝ)+3) * (4*A^(J+1)) := by
      have hv : (k:ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_right (by linarith) (by unfold A; positivity)
    _ = _ := by unfold jetBound A; ring

theorem euler_bound {p : ρ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (s : ρ → ℝ) {k J : ℕ} (hk : k ≤ J+1) (t : ℝ) :
    |E^[k] (G p s) t| ≤ jetBound J := by
  rw [E_iterate_actual,abs_mul,abs_of_pos zero_lt_two]
  have h : |∑ i, p i * F k (s i) t| ≤ jetBound J / 2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, p i * (jetBound J / 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hp _),F,abs_mul,abs_of_nonneg (sq_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (hp _)
        have h₀ := (node_pos (s i) t).le
        have h₁ := node_le_one (s i) t
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h₀ h₁)).trans
          (q_node_bound hk _ h₀ h₁)
      _ = _ := by rw [← Finset.sum_mul,hp',one_mul]
  linarith only [h]

theorem euler_diff (p s : ρ → ℝ) (k : ℕ) : Differentiable ℝ (E^[k] (G p s)) := by
  rw [E_iterate_actual]
  intro t
  exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ =>
    ((F_hasDerivAt k (s i) t).differentiableAt.const_mul (p i))) _

theorem euler_stable {p : ρ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (s : ρ → ℝ) {k J : ℕ} (hk : k ≤ J) {t : ℝ} (ht : 1 ≤ t) :
    |E^[k] (G p s) 1| ≤ |E^[k] (G p s) t| + jetBound J * (t-1) := by
  have h (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : ‖deriv (E^[k] (G p s)) x‖ ≤ jetBound J := by
    have hx' : 1 ≤ x := hx
    have hb := euler_bound hp hp' s (Nat.succ_le_succ hk) x
    rw [Function.iterate_succ_apply',E,abs_mul,abs_of_nonneg (zero_le_one.trans hx')] at hb
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) hx').trans hb
  have hc := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => euler_diff p s k x) h (show (1:ℝ) ∈ Ici (1:ℝ) from le_rfl) (show t ∈ Ici (1:ℝ) from ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
  linarith only [hc,abs_sub_abs_le_abs_sub (E^[k] (G p s) 1) (E^[k] (G p s) t),
    abs_sub_comm (E^[k] (G p s) t) (E^[k] (G p s) 1)]

theorem euler_sublevel {p : ρ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (s : ρ → ℝ) {k J N : ℕ} (hk : k ≤ J) {δ u : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : 0 ≤ u) (hr : (N:ℝ)*δ ≤ 1)
    (hl : u * (4/δ)^J + jetBound J * ((N:ℝ)*δ) < |E^[k] (G p s) 1|) :
    ((Finset.range N).filter fun i : ℕ => |G p s (1+(i:ℝ)*δ)| ≤ u).card < 2^J := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  apply grid_sublevel (euler_diff p s) k N hd hr
  intro y hy
  have h₁ := euler_stable hp hp' s hk hy.1
  have h₂ := mul_le_mul_of_nonneg_left (show y-1 ≤ (N:ℝ)*δ by linarith [hy.2])
    (jetBound_pos J).le
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ 4/δ from (le_div_iff₀ hd).mpr (by linarith)) hk) hu
  linarith only [h₁,h₂,h₃,hl]

#print axioms euler_sublevel
end Flandrin.FixedCount.Radial
