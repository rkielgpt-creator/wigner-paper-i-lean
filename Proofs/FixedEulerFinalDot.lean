module
public import FixedEulerDetectorDot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

namespace WignerPaperIFixedEuler
open Real Set Finset
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

/-! Final quantitative constants and the literal statement of the
intersections supplement Lemma 1.4 (fc:finite). The absolute
constant is explicit and uniform in the number of oscillator rows.
No bound on that number, no extra node separation, and no weakening
of the order in h. This source is not a native receipt until replay. -/

theorem log_h_bounds {h:ℝ} (hh:1≤h):
    (1/2:ℝ)≤Real.log (2*h) ∧ Real.log 2≤Real.log (2*h) ∧
      Real.log h≤Real.log (2*h):=by
  have hp:0<h:=lt_of_lt_of_le zero_lt_one hh
  have h2:Real.log 2≤Real.log (2*h):=
    Real.log_le_log (by norm_num) (by linarith)
  exact ⟨log_two_lower.trans h2,h2,Real.log_le_log hp (by linarith)⟩

theorem capacity_log_bound (l:Nat) (hl:0<l) (h:ℝ) (hh:1≤h)
    (hle:(l:ℝ)≤1000*h):
    Real.log ((l:ℝ)*GammaBound l)≤20000000*h^2*Real.log (2*h):=by
  let R:=Real.log (2*h)
  have hp:0<h:=lt_of_lt_of_le zero_lt_one hh
  have hR:1/2≤R:=(log_h_bounds hh).1
  have hR0:0≤R:=by linarith
  have h2R:Real.log 2≤R:=(log_h_bounds hh).2.1
  have hhR:Real.log h≤R:=(log_h_bounds hh).2.2
  have hl0:0<(l:ℝ):=by exact_mod_cast hl
  have logl:Real.log (l:ℝ)≤11*R:=by
    calc
      _≤Real.log (1024*h):=Real.log_le_log hl0 (by linarith)
      _=10*Real.log 2+Real.log h:=by
        rw [Real.log_mul (by norm_num) hp.ne',show (1024:ℝ)=(2:ℝ)^10 by norm_num,
          Real.log_pow];norm_num
      _≤_:=by linarith
  have logbase:Real.log (4*((l:ℝ)+4))≤13*R:=by
    calc
      _≤Real.log (4096*h):=Real.log_le_log (by positivity) (by linarith)
      _=12*Real.log 2+Real.log h:=by
        rw [Real.log_mul (by norm_num) hp.ne',show (4096:ℝ)=(2:ℝ)^12 by norm_num,
          Real.log_pow];norm_num
      _≤_:=by linarith
  have hpow:1≤(2:ℝ)^l:=one_le_pow₀ (by norm_num)
  have hB:0<Bbound l:=Bbound_pos l
  have hQ1:1≤Qbound l:=by
    unfold Qbound
    have hpow':1≤(4*((l:ℝ)+4))^l:=one_le_pow₀ (by linarith)
    linarith
  have hQ:0<Qbound l:=lt_of_lt_of_le zero_lt_one hQ1
  have hBLog:Real.log (Bbound l)≤1001*h*R:=by
    calc
      _≤Real.log (2*(2:ℝ)^l):=Real.log_le_log hB (by unfold Bbound;linarith [hpow])
      _=Real.log 2+(l:ℝ)*Real.log 2:=by
        rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      _≤R+(l:ℝ)*R:=add_le_add h2R (mul_le_mul_of_nonneg_left h2R hl0.le)
      _≤1001*h*R:=by
        have hx := mul_nonneg (sub_nonneg.mpr hle) hR0
        have hy := mul_nonneg (sub_nonneg.mpr hh) hR0
        nlinarith
  have hQLog:Real.log (Qbound l)≤13002*h*R:=by
    unfold Qbound
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have hfour : Real.log (4:ℝ) = 2*Real.log 2 := by
      calc
        _ = Real.log ((2:ℝ)^2) := by norm_num
        _ = _ := by
          rw [Real.log_pow]; norm_num
    rw [hfour]
    have hbnd:=mul_le_mul_of_nonneg_left logbase hl0.le
    have hlR:=mul_le_mul_of_nonneg_right hle hR0
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hR0]
  have hQplus:Real.log (1+Qbound l)≤13003*h*R:=by
    calc
      _≤Real.log (2*Qbound l):=Real.log_le_log (by positivity) (by linarith)
      _=Real.log 2+Real.log (Qbound l):=Real.log_mul (by norm_num) hQ.ne'
      _≤R+13002*h*R:=add_le_add h2R hQLog
      _≤_:=by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hR0]
  have hG:0<GammaBound l:=by
    unfold GammaBound
    exact mul_pos hB (pow_pos (by linarith) l)
  rw [Real.log_mul hl0.ne' hG.ne',GammaBound,
    Real.log_mul hB.ne' (by positivity),Real.log_pow]
  have hterm1:(l:ℝ)*Real.log (1+Qbound l)≤
      (l:ℝ)*(13003*h*R):=mul_le_mul_of_nonneg_left hQplus hl0.le
  have hterm2:(l:ℝ)*(13003*h*R)≤(1000*h)*(13003*h*R):=
    mul_le_mul_of_nonneg_right hle (by positivity)
  have hsq:h≤h^2:=by nlinarith
  have hr1:R≤h^2*R:=by
    apply le_of_eq_of_le (by ring:R=1*R)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hR0
  have hr2:h*R≤h^2*R:=mul_le_mul_of_nonneg_right hsq hR0
  have hthird:Real.log (l:ℝ)+(Real.log (Bbound l)+(l:ℝ)*Real.log (1+Qbound l))≤
      11*R+1001*h*R+(1000*h)*(13003*h*R):=by linarith
  have hlast : 11*R+1001*h*R+(1000*h)*(13003*h*R) ≤ 20000000*h^2*R := by
    nlinarith [hr1,hr2,mul_nonneg (sq_nonneg h) hR0]
  exact hthird.trans hlast

theorem capacity_bound (l:Nat) (hl:0<l) (h:ℝ) (hh:1≤h)
    (hle:(l:ℝ)≤1000*h):
    (l:ℝ)*GammaBound l≤Real.exp (20000000*h^2*Real.log (2*h)):=by
  exact (Real.log_le_iff_le_exp
    (by
      have hl0 : 0 < (l:ℝ) := by exact_mod_cast hl
      have hG : 0 < GammaBound l := by
        unfold GammaBound
        exact mul_pos (Bbound_pos l) (pow_pos (by linarith [Qbound_nonneg l]) l)
      exact mul_pos hl0 hG : 0 < (l:ℝ)*GammaBound l)).mp
    (capacity_log_bound l hl h hh hle)

theorem capacity_times_threshold (l:Nat) (hl:0<l) (h:ℝ) (hh:1≤h)
    (hle:(l:ℝ)≤1000*h):
    (l:ℝ)*GammaBound l*Real.exp (-20010000*h^2*Real.log (2*h))≤
      Real.exp (-1005*h):=by
  let R:=Real.log (2*h)
  have hR:1/2≤R:=(log_h_bounds hh).1
  have hsq:h≤h^2:=by nlinarith
  have hhr:0≤h^2:=sq_nonneg _
  have hp:(1/2:ℝ)*h^2≤R*h^2:=mul_le_mul_of_nonneg_right hR hhr
  calc
    _≤Real.exp (20000000*h^2*R)*Real.exp (-20010000*h^2*R):=
      mul_le_mul_of_nonneg_right (capacity_bound l hl h hh hle) (Real.exp_pos _).le
    _=Real.exp (-10000*h^2*R):=by rw [←Real.exp_add];congr 1;ring
    _≤_:=Real.exp_le_exp.mpr (by nlinarith [hp,hsq])

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- Full literal finite Euler derivative lower bound. Absolute
constant C=20,010,000 is independent of every finite index set,
all weights, all real nodes, and h. The manuscript's original
unspecified C may therefore be chosen once and for all. -/
theorem finiteEuler_lower (p s:ι→ℝ) (h:ℝ)
    (hh:1≤h) (hp:∀ i,0≤p i) (hnorm:∑ i,p i=1)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ∃ j:Nat,(j:ℝ)≤20010000*h ∧
      Real.exp (-20010000*h^2*Real.log (2*h))≤|(E^[j]) (G p s) 1|:=by
  let u:ι→ℝ:=fun i=>node (s i) 1
  let L:= (smallNodes u).card
  let l:=witnessDegree (smallNodes u)
  let b:=mean (witness u)
  let T:=Real.exp (-20010000*h^2*Real.log (2*h))
  have hu:∀ i,u i∈Set.Icc (0:ℝ) 1:=fun i=>⟨(node_pos _ _).le,node_le_one _ _⟩
  have hulo:∀ i,Real.exp (-2*h)≤u i:=node_at_one_bounds s h hs
  have hL:(L:ℝ)≤4*h:=smallNodes_count s h hs
  have hL1:((L+1:Nat):ℝ)≤5*h:=by rw [Nat.cast_succ];linarith
  have hl:0<l:=by unfold l witnessDegree;omega
  have hle:(l:ℝ)≤1000*h:=by
    dsimp [l,witnessDegree,witnessPower,L]
    push_cast
    change 2*(L:ℝ)+128*((L:ℝ)+1)+1≤1000*h
    linarith
  have hb:Real.exp (-1000*h)≤b:=by
    exact (Real.exp_le_exp.mpr (by linarith [hL1])).trans (witness_mean_lower u hu)
  obtain ⟨γ,hγ,hdet⟩:=witness_signed_detector p u h hp hnorm hu hulo
  by_contra hfailure
  push Not at hfailure
  have hsmall:∀ j<l,|S j p u|≤T:=by
    intro j hj
    have hjR:(j:ℝ)≤(l:ℝ):=by exact_mod_cast hj.le
    have hmax:(j:ℝ)≤20010000*h:=by linarith
    have hc:=hfailure j hmax
    rw [E_at_one] at hc
    exact hc.le
  have hsum: |∑ j∈Finset.range l,γ j*S j p u|≤(l:ℝ)*GammaBound l*T:=by
    calc
      _≤∑ j∈Finset.range l,|γ j*S j p u|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ _j∈Finset.range l,GammaBound l*T:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hγ j (Finset.mem_range.1 hj))
          (hsmall j (Finset.mem_range.1 hj)) (abs_nonneg _) (GammaBound_nonneg l)
      _=_:=by simp [nsmul_eq_mul,mul_assoc]
  have hupper:|∑ j∈Finset.range l,γ j*S j p u|≤Real.exp (-1005*h):=
    hsum.trans (capacity_times_threshold l hl h hh hle)
  have hlower:2*Real.exp (-1004*h)≤|∑ j∈Finset.range l,γ j*S j p u|:=by
    calc
      _=2*Real.exp (-1000*h)*Real.exp (-4*h):=by
        rw [mul_assoc,←Real.exp_add];congr 1;ring
      _≤2*b*Real.exp (-4*h):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (Real.exp_pos _).le
      _≤_:=hdet
  have hstrict:Real.exp (-1005*h)<Real.exp (-1004*h):=
    Real.exp_lt_exp.mpr (by linarith)
  linarith [hlower.trans hupper,Real.exp_pos (-1004*h)]

/-- Paper formulation with one unspecified absolute constant.
The proof above chooses it independently of the finite type. -/
theorem fc_finite (p s:ι→ℝ) (h:ℝ) (hh:1≤h)
    (hp:∀ i,0≤p i) (hnorm:∑ i,p i=1)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ∃ j:Nat,(j:ℝ)≤20010000*h ∧
      |(E^[j]) (G p s) 1|≥Real.exp (-20010000*h^2*Real.log (2*h)):=
  finiteEuler_lower p s h hh hp hnorm hs

#print axioms log_h_bounds
#print axioms capacity_log_bound
#print axioms capacity_bound
#print axioms capacity_times_threshold
#print axioms finiteEuler_lower
#print axioms fc_finite
end
end WignerPaperIFixedEuler
