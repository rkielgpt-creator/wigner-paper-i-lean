module
public import RateFormula
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
The unbalanced branch of the truncated comparison. In weight coordinates
U = exp(-2u), the auxiliary variable b solves 2b(1-U+bU) = x.
The maximizing trial has exp(-2t) = b / (1-U+bU).
-/

noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology Wigner.Strip

def root (x U : ℝ) := (√((1-U)^2+2*x*U) - (1-U))/(2*U)
def normDen (b U : ℝ) := 1-U + b*U
def shift (x u : ℝ) :=
  -log (root x (E u) / normDen (root x (E u)) (E u)) / 2

variable {x U u t b q s : ℝ}

theorem root_eq (hx : 0 < x) (hx' : x < 2) (hu : 0 < U) (hu' : U < 1) :
    0 < root x U ∧ root x U < 1 ∧ 2 * root x U * normDen (root x U) U = x := by
  have h := Real.sq_sqrt (show 0 ≤ (1-U)^2+2*x*U by positivity)
  have h0 := Real.sqrt_nonneg ((1-U)^2+2*x*U)
  unfold root normDen
  refine ⟨div_pos (sub_pos.mpr ?_) (by positivity), (div_lt_iff₀ (by positivity)).mpr ?_, ?_⟩
  · nlinarith only [h,h0,hu',mul_pos hx hu]
  · nlinarith only [h,h0,hu,mul_lt_mul_of_pos_right hx' hu]
  · field_simp
    rw [show 2*x*U = 2*U*x by ring] at h
    linarith only [h]

theorem shift_eq (hx : 0 < x) (hx' : x < 2) (hu : 0 < u) :
    0 < shift x u ∧ E (shift x u) = root x (E u) / normDen (root x (E u)) (E u) := by
  obtain ⟨hb,hb',_⟩ := root_eq hx hx' (E_pos u) (E_small hu)
  have hD : root x (E u) < normDen (root x (E u)) (E u) := by
    unfold normDen
    nlinarith only [mul_pos (sub_pos.mpr hb') (sub_pos.mpr (E_small hu))]
  have h1 := div_pos hb (hb.trans hD)
  have h2 := (div_lt_one (hb.trans hD)).mpr hD
  unfold shift
  refine ⟨div_pos (neg_pos.mpr (log_neg h1 h2)) (by norm_num), ?_⟩
  change exp (-2 * (-log _ / 2)) = _
  rw [show -2 * (-log (root x (E u) / normDen (root x (E u)) (E u)) / 2) =
      log (root x (E u) / normDen (root x (E u)) (E u)) by ring, exp_log h1]

theorem shift_diff (hx : 0 < x) (hx' : x < 2) (hu : 0 < u) :
    DifferentiableAt ℝ (shift x) u := by
  have hU := E_pos u
  have hu' := E_small hu
  obtain ⟨hb,hb',_⟩ := root_eq hx hx' hU hu'
  have hD : 0 < normDen (root x (E u)) (E u) :=
    add_pos (sub_pos.mpr hu') (mul_pos hb hU)
  have hpos : 0 < (1 - E u)^2 + 2*x*E u := by positivity
  have hroot : DifferentiableAt ℝ (fun a => root x (E a)) u := by
    unfold root E at *
    fun_prop (disch := first | exact hpos.ne' | exact (mul_pos (by norm_num) hU).ne')
  have hden : DifferentiableAt ℝ (fun a => normDen (root x (E a)) (E a)) u := by
    have he : DifferentiableAt ℝ E u := by unfold E; fun_prop
    exact ((differentiableAt_const _).sub he).add (hroot.mul he)
  exact (((hroot.div hden hD.ne').log (div_pos hb hD).ne').neg).div_const _

def leftSlope (T U : ℝ) := 2*T*(1-U)^2/(1-T*U)^2

theorem shift_slopes (hx : 0 < x) (hx' : x < 2) (hu : 0 < u) :
    leftSlope (E (shift x u)) (E u) = x ∧
    leftSlope (E u) (E (shift x u)) = 2*E u*(1-root x (E u))^2 := by
  rw [(shift_eq hx hx' hu).2]
  obtain ⟨hb,_,he⟩ := root_eq hx hx' (E_pos u) (E_small hu)
  generalize hU : E u = v at *
  generalize hB : root x v = a at *
  have hv : 0 < v := hU ▸ E_pos _
  have hv' : 0 < 1-v := sub_pos.mpr (hU ▸ E_small hu)
  have hn : 0 < normDen a v := add_pos hv' (mul_pos hb hv)
  have hi : 1 - a/normDen a v * v = (1-v)/normDen a v := by
    field_simp
    unfold normDen; ring
  have hj : 1 - a/normDen a v = (1-a)*(1-v)/normDen a v := by
    field_simp
    unfold normDen; ring
  unfold leftSlope
  rw [mul_comm v (a/normDen a v),hi,hj]
  constructor
  · rw [←he]; field_simp
  · field_simp

theorem shift_opt (hx : 0 < x) (hx' : x < 2) (hu : 0 < u) :
    C u x = pair (E (shift x u)) (E u) - x*(shift x u + u) := by
  have ht := (shift_eq hx hx' hu).1
  have h : marginal (K u) (-1) (shift x u + u) = x := by
    refine Eq.trans ?_ (shift_slopes hx hx' hu).1
    have hU := E_pos u
    have hh : E (shift x u + u) = E (shift x u) * E u := decay.add _ _
    unfold marginal K leftSlope
    rw [hh,neg_one_mul,←sub_eq_add_neg]
    field_simp
  have hp : pair (E (shift x u)) (E u) = crossPay u (shift x u + u) := pair_pay hu ht.le
  rw [hp]
  exact (cross_adm hu).opt _ (by linarith) h

end Wigner.Fock.Rate

/-! A derivative test in the remaining parameter. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Wigner.Strip

variable {x t u q s : ℝ}

theorem E_der (t : ℝ) : HasDerivAt E (E t * (-2)) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (-2:ℝ)).exp)

theorem pair_der {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a q) (hg : HasDerivAt g b q) (hp : 0 < f q) (hu : 0 < g q) :
    HasDerivAt (fun z => pair (E (f z)) (E (g z)))
      (leftSlope (E (f q)) (E (g q)) * a + leftSlope (E (g q)) (E (f q)) * b) q := by
  have h := (E_der (f q)).comp q hf
  have i := (E_der (g q)).comp q hg
  have he : 1 - E (f q) * E (g q) ≠ 0 := by
    have h1 : E (f q) * E (g q) = E (f q + g q) := (decay.add _ _).symm
    exact (sub_pos.mpr (h1.trans_lt (E_small (by linarith)))).ne'
  have hd := (((h.const_sub 1).mul (i.const_sub 1)).div ((h.mul i).const_sub 1) he)
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply,Function.comp_apply,leftSlope,mul_comm (E (g q)) (E (f q))]
  ring

def G (x s q : ℝ) := pair (E (shift x (q+s))) (E (q+s)) -
    x * (shift x (q+s) + s) - diagPay q

def gain (x s q : ℝ) := 2*E (q+s) * (1-root x (E (q+s)))^2 - marginal 1 1 q

theorem G_der (hx : 0 < x) (hx' : x < 2) (hs : 0 < s) (hq : 0 ≤ q) :
    HasDerivAt (G x s) (gain x s q) q := by
  have hq' := (hasDerivAt_id' q).add_const s
  have hu : 0 < q+s := by linarith
  have ht := (shift_diff hx hx' hu).hasDerivAt.comp q hq'
  have hd := pair_der ht hq' (shift_eq hx hx' hu).1 hu
  have hj : HasDerivAt diagPay (marginal 1 1 q) q := by
    simpa [diagPay] using diag_adm.der (1/2) 0 q hq
  convert (hd.sub ((ht.add_const s).const_mul x)).sub hj using 1
  · rfl
  simp only [Function.comp_apply,(shift_slopes hx hx' hu).1,(shift_slopes hx hx' hu).2,
    gain,mul_one]
  ring

def level (r Q : ℝ) :=
  1 - (1+r^2*Q)/(r*(1+Q)) + Q/(1+Q)^2


theorem root_sign {r Q U : ℝ} (hr : 0 < r) (hr' : r < 1) (hQ : 0 < Q)
    (hU : U = r^2*Q) (hu : 0 < U) (hu' : U < 1) (hx : 0 < x) (hx' : x < 2) :
    0 ≤ 2*U*(1-root x U)^2 - 2*1*Q/(1+1*Q)^2 ↔ x/2 ≤ level r Q := by
  obtain ⟨hb,hb',he⟩ := root_eq hx hx' hu hu'
  let b := root x U
  let k := r*(1+Q)
  have hk : 0 < k := by unfold k; positivity
  have hdiv : U/k < 1 := by
    rw [div_lt_one hk,hU]
    unfold k
    nlinarith only [hr,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr' hr) hQ]
  let a := 1 - 1/k
  have hid : level r Q = a*normDen a U := by
    unfold level a k normDen
    rw [hU]
    field_simp
    ring
  have hmono : x/2 ≤ level r Q ↔ b ≤ a := by
    have hd : normDen a U = 1 - U/k := by unfold normDen a; field_simp; ring
    have hh := add_pos (sub_pos.mpr hdiv) (mul_pos hb hu)
    have eq : level r Q - x/2 = (a-b)*(1-U/k+b*U) := by
      rw [hid,←hd]
      change 2*b*normDen b U = x at he
      have htmp : x/2 = b*normDen b U := by linarith only [he]
      rw [htmp]
      unfold normDen
      ring
    rw [←sub_nonneg,eq,mul_nonneg_iff_of_pos_right hh,sub_nonneg]
  rw [hmono]
  have heq : 2*U*(1-b)^2 - 2*1*Q/(1+1*Q)^2 =
      2*Q/(1+Q)^2 * ((k*(1-b))^2 - 1) := by
    rw [hU]
    unfold k
    rw [one_mul]
    field_simp
  change 0 ≤ 2*U*(1-b)^2 - 2*1*Q/(1+1*Q)^2 ↔ b ≤ a
  rw [heq,mul_nonneg_iff_of_pos_left (by positivity),sub_nonneg]
  have hb0 : 0 < k*(1-b) := mul_pos hk (sub_pos.mpr hb')
  rw [show (1:ℝ) ≤ (k*(1-b))^2 ↔ 1 ≤ k*(1-b) from by
    constructor <;> intro h <;> nlinarith only [h,hb0]]
  unfold a
  rw [le_sub_comm,div_le_iff₀ hk,mul_comm k]

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Wigner.Strip

variable {x t u q s : ℝ}

theorem level_decr {r a b : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ha : 0 ≤ a) (hb : a < b) : level r (E b) ≤ level r (E a) := by
  have he := E_anti hb
  have hp := E_pos a
  have hq := E_pos b
  have h1 : (1+r^2*E a)/(r*(1+E a)) ≤ (1+r^2*E b)/(r*(1+E b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg hr.le (mul_nonneg
      (sub_nonneg.mpr (show r^2 ≤ 1 by nlinarith)) (sub_nonneg.mpr he.le))]
  have h2 : E b/(1+E b)^2 ≤ E a/(1+E a)^2 := by
    have h := diag_adm.decr ha hb
    simp only [marginal,one_mul,mul_one,mul_div_assoc] at h
    linarith only [h]
  exact add_le_add (sub_le_sub_left h1 _) h2

theorem gain_level (hx : 0 < x) (hx' : x < 2) (hs : 0 < s) (hq : 0 ≤ q) :
    0 ≤ gain x s q ↔ x/2 ≤ level (exp (-s)) (E q) := by
  have he : E (q+s) = exp (-s)^2*E q := by
    rw [show E (q+s) = E q * E s from decay.add _ _, mul_comm]
    unfold E
    rw [show -2*s = -s + -s by ring,exp_add,sq]
  exact root_sign (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) (E_pos _) he
    (E_pos _) (E_small (by linarith)) hx hx'

theorem G_min (hx : 0 < x) (hx' : x < 2) (hs : 0 < s) (hq : 0 ≤ q) (hu : q ≤ u) :
    min (G x s 0) (G x s u) ≤ G x s q := by
  have mvt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      ∃ z ∈ Ioo a b, gain x s z = (G x s b - G x s a)/(b-a) := by
    apply exists_hasDerivAt_eq_slope (G x s) (gain x s) hab
    · exact fun z hz => (G_der hx hx' hs (ha.trans hz.1)).continuousAt.continuousWithinAt
    · exact fun z hz => G_der hx hx' hs (ha.trans hz.1.le)
  rcases hq.eq_or_lt with h|h
  · subst q; exact min_le_left _ _
  rcases hu.eq_or_lt with e|e
  · subst q; exact min_le_right _ _
  obtain ⟨a,ha,he⟩ := mvt le_rfl h
  obtain ⟨b,hb,hf⟩ := mvt hq e
  by_cases hn : 0 ≤ gain x s b
  · have h1 := (gain_level hx hx' hs (hq.trans hb.1.le)).mp hn
    have h2 := level_decr (exp_pos (-s)) (exp_lt_one_iff.mpr (by linarith))
        ha.1.le (ha.2.trans hb.1)
    have h3 := (gain_level hx hx' hs ha.1.le).mpr (h1.trans h2)
    rw [he] at h3
    have hh := (le_div_iff₀ (sub_pos.mpr h)).mp h3
    exact (min_le_left _ _).trans (by linarith only [hh])
  · have h1 := lt_of_not_ge hn
    rw [hf,div_lt_iff₀ (sub_pos.mpr e)] at h1
    exact (min_le_right _ _).trans (by linarith only [h1])

end Wigner.Fock.Rate
