module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact late-index selection in Paper I, equation (3.6)

Ryan Kielhorn, *Sharp Wigner bounds for quadrics and planar convex sets*,
owner's 26 December 2026 author PDF, p.17.
OUR-ADAPTATION. The two jumps and width contraction are the
manuscript's. Instead of summing the recurrence, a finite Lyapunov bound
encodes exactly the same contradiction. No analytic growth theorem enters.
-/

noncomputable section
namespace Wigner.NegativeCorrection

def carrierDyadicWidth (x : ℕ → ℝ) (j : ℕ) : ℝ := x (j+1)-x j

theorem carrier_dyadic_width_le {x : ℕ → ℝ}
    (hdouble : ∀ j, carrierDyadicWidth x (j+1) ≤ 2*carrierDyadicWidth x j)
    (j t : ℕ) :
    carrierDyadicWidth x (j+t) ≤ (2 : ℝ)^t*carrierDyadicWidth x j := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ 2*carrierDyadicWidth x (j+t) := by
        simpa [Nat.add_assoc] using hdouble (j+t)
      _ ≤ 2*((2:ℝ)^t*carrierDyadicWidth x j) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem carrier_dyadic_jump_bound {x : ℕ → ℝ}
    (hdouble : ∀ j, carrierDyadicWidth x (j+1) ≤ 2*carrierDyadicWidth x j)
    (j t : ℕ) :
    x (j+t) - x j ≤ ((2 : ℝ)^t-1)*carrierDyadicWidth x j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := carrier_dyadic_width_le hdouble j t
    calc
      _ = x (j+t)-x j + carrierDyadicWidth x (j+t) := by
        simp only [carrierDyadicWidth,Nat.add_assoc]; ring
      _ ≤ ((2:ℝ)^t-1)*carrierDyadicWidth x j +
          (2:ℝ)^t*carrierDyadicWidth x j := add_le_add ih h
      _ = _ := by rw [pow_succ]; ring

private theorem carrier_pow_two_large (j : ℕ) : (j : ℝ)+1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show 0 ≤ (j:ℝ) by positivity]

/-- The literal three simultaneous selection conditions (3.6), at an
arbitrarily late natural index. The dyadic index may have been shifted by a
fixed initial integer; the scale inequality here is at least as strong
as the one after that shift. -/
theorem carrier_dyadic_good_index {x : ℕ → ℝ}
    (hxone : ∀ j, 1 ≤ x j)
    (hxmono : Monotone x)
    (hxunbounded : ∀ R : ℝ, ∃ j, R < x j)
    (hdouble : ∀ j, carrierDyadicWidth x (j+1) ≤ 2*carrierDyadicWidth x j)
    (hsmall : ∀ (n : ℕ), 0 < n → ∀ N : ℕ, ∃ j ≥ N,
      carrierDyadicWidth x j ≤ x j/(n:ℝ))
    (n N : ℕ) (hn : 0 < n) :
    ∃ j ≥ N, carrierDyadicWidth x j ≤ x j/(n:ℝ) ∧
      (n:ℝ) ≤ (2:ℝ)^j*carrierDyadicWidth x j ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ 2*n+1 →
        carrierDyadicWidth x j/2 ≤ carrierDyadicWidth x (j+s) := by
  classical
  let d := carrierDyadicWidth x
  let J := max N (2*n*n)
  let M := 2*n+1
  let B : ℝ := 2^M
  let e (j : ℕ) : ℝ := 2*(n:ℝ)/(2:ℝ)^j
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hB : 0 < B := by dsimp [B]; positivity
  have hd (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (hxmono (Nat.le_succ j))
  have he (j : ℕ) : 0 ≤ e j := by dsimp [e]; positivity
  have hLate (j : ℕ) (hj : J ≤ j) : e j ≤ x j/(n:ℝ) := by
    have hj' : 2*n*n ≤ j := (le_max_right _ _).trans hj
    have hjR : 2*(n:ℝ)*(n:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj'
    have hpow : 2*(n:ℝ)*(n:ℝ) ≤ (2:ℝ)^j := by linarith [carrier_pow_two_large j]
    apply (le_div_iff₀ hnR).mpr
    calc
      _ = (2*(n:ℝ)*(n:ℝ))/(2:ℝ)^j := by dsimp [e]; ring
      _ ≤ 1 := (div_le_one₀ (by positivity)).mpr hpow
      _ ≤ _ := hxone _
  have heDrop (j j' : ℕ) (hjj' : j < j') : e j' ≤ e j/2 := by
    have hp : (2:ℝ)^(j+1) ≤ (2:ℝ)^j' :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [e]
    calc
      _ ≤ 2*(n:ℝ)/(2:ℝ)^(j+1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      _ = _ := by rw [pow_succ,div_div]
  obtain ⟨j₀,hj₀,hj₀small⟩ := hsmall n hn J
  by_contra! hnone
  let S := {j : ℕ // J ≤ j ∧ d j ≤ x j/(n:ℝ)}
  have hStep (a : S) :
      ∃ b : S, a.val < b.val ∧ b.val ≤ a.val + M ∧
        d b.val ≤ d a.val/2 + e a.val := by
    let j := a.val
    have hj : J ≤ j := a.property.1
    have hjsmall : d j ≤ x j/(n:ℝ) := a.property.2
    by_cases hsize : (n:ℝ) ≤ (2:ℝ)^j*d j
    · have hfail : ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧ d (j+s) < d j/2 :=
        hnone j ((le_max_left _ _).trans hj) hjsmall hsize
      obtain ⟨s,hs,hsm,hdrop⟩ := hfail
      have hjs : j ≤ j+s := Nat.le_add_right _ _
      have hsmall' : d (j+s) ≤ x (j+s)/(n:ℝ) := by
        have hh := div_le_div_of_nonneg_right (hxmono hjs) hnR.le
        linarith [hd j]
      refine ⟨⟨j+s,hj.trans hjs,hsmall'⟩,?_,?_,?_⟩
      · change j < j+s; omega
      · change j+s ≤ j+M; omega
      · change d (j+s) ≤ d j/2 + e j
        linarith [he j]
    · have hsize' : d j < (n:ℝ)/(2:ℝ)^j := by
        apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
        rw [mul_comm]
        exact lt_of_not_ge hsize
      have hdrop : d (j+1) ≤ e j := by
        calc
          d (j+1) ≤ 2*d j := hdouble j
          _ ≤ 2*((n:ℝ)/(2:ℝ)^j) :=
            mul_le_mul_of_nonneg_left hsize'.le (by norm_num)
          _ = e j := by dsimp [e]; ring
      have hjs : j ≤ j+1 := Nat.le_succ _
      have hsmall' : d (j+1) ≤ x (j+1)/(n:ℝ) :=
        (hdrop.trans (hLate j hj)).trans (div_le_div_of_nonneg_right (hxmono hjs) hnR.le)
      refine ⟨⟨j+1,hj.trans hjs,hsmall'⟩,?_,?_,?_⟩
      · change j < j+1; omega
      · change j+1 ≤ j+M; dsimp [M]; omega
      · change d (j+1) ≤ d j/2+e j
        linarith [hd j]
  let next : S → S := fun a => Classical.choose (hStep a)
  have hnext (a : S) := Classical.choose_spec (hStep a)
  let init : S := ⟨j₀,hj₀,hj₀small⟩
  let visit : ℕ → S := fun m => Nat.rec init (fun _ a => next a) m
  let potential (j : ℕ) : ℝ := x j + 2*B*d j + 4*B*e j
  have hPstep (a b : S) (hab : a.val < b.val) (habM : b.val ≤ a.val+M)
      (hdrop : d b.val ≤ d a.val/2+e a.val) : potential b.val ≤ potential a.val := by
    let j := a.val
    let j' := b.val
    let t := j'-j
    have htt : t ≤ M := by dsimp [t,j,j']; omega
    have hjoin : j+t = j' := by dsimp [t,j,j']; omega
    have hxjump : x j' - x j ≤ B*d j := by
      have h := carrier_dyadic_jump_bound hdouble j t
      rw [hjoin] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (hd j))
      have hp : (2:ℝ)^t ≤ (2:ℝ)^M := pow_le_pow_right₀ (by norm_num) htt
      dsimp [B]
      linarith
    have her := heDrop j j' hab
    have hw := mul_le_mul_of_nonneg_left hdrop (show 0 ≤ 2*B by positivity)
    have herr := mul_le_mul_of_nonneg_left her (show 0 ≤ 4*B by positivity)
    change x j' + 2*B*d j' + 4*B*e j' ≤ x j + 2*B*d j + 4*B*e j
    change 2*B*d j' ≤ 2*B*(d j/2+e j) at hw
    linarith only [hxjump, hw, herr]
  have hvisitIndex (m : ℕ) : m ≤ (visit m).val := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      change m+1 ≤ (next (visit m)).val
      have h := (hnext (visit m)).1
      change (visit m).val < (next (visit m)).val at h
      omega
  have hvisitPotential (m : ℕ) : potential (visit m).val ≤ potential j₀ := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      change potential (next (visit m)).val ≤ _
      have h := hnext (visit m)
      exact (hPstep (visit m) (next (visit m)) h.1 h.2.1 h.2.2).trans ih
  obtain ⟨m,hm⟩ := hxunbounded (potential j₀)
  have hm' : x m ≤ x (visit m).val := hxmono (hvisitIndex m)
  have hpot : x (visit m).val ≤ potential (visit m).val := by
    unfold potential
    linarith [mul_nonneg (show 0 ≤ 2*B by positivity) (hd (visit m).val),
      mul_nonneg (show 0 ≤ 4*B by positivity) (he (visit m).val)]
  exact (not_le_of_gt hm) (hm'.trans (hpot.trans (hvisitPotential m)))

#print axioms carrier_dyadic_width_le
#print axioms carrier_dyadic_jump_bound
#print axioms carrier_dyadic_good_index
end Wigner.NegativeCorrection
