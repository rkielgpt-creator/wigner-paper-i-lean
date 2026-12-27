module
public import FixedCountExceptional

@[expose] public section

/-! # Selecting finitely many dilations, uniformly in the row count -/
noncomputable section
namespace Flandrin.FixedCount.Radial
open Real WignerPaperIFixedEuler Augmented MeasureTheory

def budget (h : ℝ) : ℝ := 20010002 * h

def cutoff (h : ℝ) : ℝ := exp (-1000 * (budget h)^4)

theorem budget_bounds {h : ℝ} (hh : 1 ≤ h) : 1 ≤ budget h ∧ h ≤ budget h := by
  unfold budget
  constructor <;> linarith

theorem jet_exp {J : ℕ} {L : ℝ} (hL : 1 ≤ L) (hj : (J:ℝ) ≤ L) :
    jetBound J ≤ exp (100*L^2) := by
  have h : 0 < L := zero_lt_one.trans_le hL
  have hj' : ((J+1:ℕ):ℝ) ≤ 2*L := by push_cast;linarith
  have h₁ : 8 * ((J:ℝ)+3) ≤ exp (32*L) := by linarith [add_one_le_exp (32*L)]
  have h₂ : 4 * ((J:ℝ)+5) ≤ exp (24*L) := by linarith [add_one_le_exp (24*L)]
  unfold jetBound
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hj' h.le,mul_le_mul_of_nonneg_right hL h.le,
    sq_nonneg L]

theorem sample_count {m J : ℕ} {L h : ℝ} (hm : (m:ℝ) ≤ L) (hj : (J:ℝ) ≤ L)
    (hh : h ≤ L) :
    (8:ℝ)^m * 2^J * exp h ≤ exp (12*L) := by
  have h₈ : 8 ≤ exp 8 := by linarith [add_one_le_exp 8]
  have h₂ : 2 ≤ exp 2 := by linarith [add_one_le_exp 2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₈ m)
    (pow_le_pow_left₀ (by norm_num) h₂ J) (by positivity) (by positivity))
    (exp_pos h).le).trans ?_
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) J]

theorem sample_mass {N : ℕ} {L : ℝ} (hL : 1 ≤ L) (hn : (N:ℝ) ≤ exp (20*L)) :
    (N:ℝ)*exp (-300*L^3) ≤ exp (-280*L^3) := by
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [le_self_pow₀ hL (by decide : (3:ℕ) ≠ 0)]

theorem sample_small {J : ℕ} {L : ℝ} (hL : 1 ≤ L) (hj : (J:ℝ) ≤ L) :
    exp (-1000*L^4) * (4/exp (-300*L^3))^J ≤ exp (-5*L^3) := by
  have h₄ : (4:ℝ) / exp (-300*L^3) ≤ exp (304*L^3) := by
    rw [div_le_iff₀ (exp_pos _),← exp_add]
    linarith only [add_one_le_exp (304*L^3 + -300*L^3),
      one_le_pow₀ (n := 3) hL]
  have hp : 0 < L := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₄ J)
    (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ L^3 by positivity),
    pow_le_pow_right₀ hL (by decide : 3 ≤ (4:ℕ)),show 0 ≤ L^3 by positivity]

theorem detector_threshold {h : ℝ} (hh : 1 ≤ h) :
    exp (-5*(budget h)^3) + exp (-5*(budget h)^3) <
      exp (-20010000*h^2*log (2*h)) := by
  have hl : log (2*h) ≤ 2*h := by linarith [log_le_sub_one_of_pos (by linarith : 0 < 2*h)]
  have h₂ : (2:ℝ) < exp 2 := by linarith [add_one_le_exp 2]
  rw [← two_mul]
  refine (mul_lt_mul_of_pos_right h₂ (exp_pos _)).trans_le ?_
  rw [← exp_add,exp_le_exp]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg h),one_le_pow₀ (n := 3) hh]

theorem samples_exist {m : ℕ} {h : ℝ} (hh : 1 ≤ h) (hm : (m:ℝ) ≤ h) :
    Nonempty (Samples m h (cutoff h)) := by
  let L := budget h
  let J := ⌈20010000*h⌉₊
  let N := ⌈exp (12*L)⌉₊
  have hL : 1 ≤ L := (budget_bounds hh).1
  have hL' : h ≤ L := (budget_bounds hh).2
  have hJ : (J:ℝ) ≤ L := by
    unfold J L budget
    linarith [Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 20010000*h)]
  have hN : (N:ℝ) ≤ exp (20*L) := by
    have h₀ : 1 ≤ exp (12*L) := one_le_exp_iff.mpr (by linarith)
    have h₁ : (2:ℝ) ≤ exp (8*L) := by linarith [add_one_le_exp (8*L)]
    rw [show 20*L = 8*L+12*L by ring,exp_add]
    exact (Nat.ceil_lt_add_one (exp_pos (12*L)).le).le.trans
      ((show exp (12*L) + 1 ≤ 2*exp (12*L) by linarith).trans
        (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le))
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hw := sample_mass hL hN
  refine ⟨⟨J,N,exp (-300*L^3),Nat.le_ceil _,(sample_count (hm.trans hL') hJ hL').trans
    (Nat.le_ceil _),exp_pos _,exp_le_one_iff.mpr (by linarith only [show 0 ≤ L^3 by positivity]),
    hw.trans (exp_le_one_iff.mpr (by linarith only [show 0 ≤ L^3 by positivity])),?_⟩⟩
  refine lt_of_le_of_lt (add_le_add (sample_small hL hJ) ?_) (detector_threshold hh)
  refine (mul_le_mul (jet_exp hL hJ) hw (by positivity) (exp_pos _).le).trans ?_
  change _ ≤ exp (-5*L^3)
  rw [← exp_add,exp_le_exp]
  linarith only [pow_le_pow_right₀ hL (by decide : 2 ≤ (3:ℕ)),show 0 ≤ L^3 by positivity]

theorem exceptional_bound {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι) {R h : ℝ}
    (hh : 1 ≤ h) (hm : (Fintype.card ι:ℝ) ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ T j j j) (hR : 0 < R)
    (hcol : cubicWeight energy b (T j j j) j = R^3) :
    volume.real (exceptional T energy b j R h (cutoff h)) ≤ exp (-h) := by
  obtain ⟨w⟩ := samples_exist hh hm
  exact exceptional_volume T energy b j hh hE hb htau hR hcol (exp_pos _).le w

#print axioms exceptional_bound
end Flandrin.FixedCount.Radial
