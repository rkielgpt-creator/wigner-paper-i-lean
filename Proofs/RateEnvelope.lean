module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The variational problem for the sharp subcritical rate. Both the diagonal
and cross actions have the same elementary form in the weight variable.
The proofs use finite trials, including when no finite optimizer exists. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology

def envelope (f : ℝ → ℝ) (l x : ℝ) : ℝ :=
  sSup ((fun t => f t - x*t) '' Ici l)

variable {f : ℝ → ℝ} {l d x y : ℝ}

theorem env_le (hf : ∀ t ≥ l, f t - x*t ≤ d) : envelope f l x ≤ d := by
  apply csSup_le ((nonempty_Ici (a:=l)).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact hf t ht

theorem trial (hf : ∀ t ≥ l, f t ≤ d) (hl : 0 ≤ l) (hx : 0 ≤ x)
    {t : ℝ} (ht : l ≤ t) : f t - x*t ≤ envelope f l x := by
  apply le_csSup _ (mem_image_of_mem _ (mem_Ici.mpr ht))
  refine ⟨d, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (sub_le_self _ (mul_nonneg hx (hl.trans hu))).trans (hf u hu)

theorem env_anti (hf : ∀ t ≥ l, f t ≤ d) (hl : 0 ≤ l) (hx : 0 ≤ x) (h : x ≤ y) :
    envelope f l y ≤ envelope f l x := by
  apply env_le
  intro t ht
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (hl.trans ht)) _).trans
    (trial hf hl hx ht)

theorem env_zero (hf : ∀ t ≥ l, f t ≤ d) (hl : 0 ≤ l)
    (hd : Tendsto f atTop (𝓝 d)) : envelope f l 0 = d := by
  refine le_antisymm (env_le (by simpa using hf)) (le_of_tendsto hd ?_)
  filter_upwards [eventually_ge_atTop l] with t ht
  simpa using trial hf hl (show (0:ℝ) ≤ 0 from le_rfl) ht

theorem env_cont (hf : ∀ t ≥ l, f t ≤ d) (hl : 0 ≤ l) :
    ContinuousOn (envelope f l) (Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨t,ht,rfl⟩,ha'⟩ := exists_lt_of_lt_csSup
      ((nonempty_Ici (a:=l)).image (fun u => f u - x*u)) ha
    have hc : ContinuousWithinAt (fun y : ℝ => f t - y*t) (Ici 0) x := by fun_prop
    filter_upwards [self_mem_nhdsWithin, hc (Ioi_mem_nhds ha')] with y hy h
    exact lt_of_lt_of_le (show a < f t - y*t from h) (trial hf hl hy ht)
  · intro b hb
    by_cases he : x = 0
    · subst x
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact lt_of_le_of_lt (env_anti hf hl le_rfl hy) hb
    have hx' := lt_of_le_of_ne hx0 (Ne.symm he)
    have hc : ContinuousWithinAt (fun y : ℝ => (x-y)*d + y*envelope f l x - x*b)
        (Ici 0) x := by fun_prop
    have hn : (x-x)*d + x*envelope f l x - x*b < 0 := by
      nlinarith only [mul_lt_mul_of_pos_left hb hx']
    filter_upwards [self_mem_nhdsWithin, hc (Iio_mem_nhds hn)] with y hy h
    rcases le_total x y with hxy | hxy
    · exact lt_of_le_of_lt (env_anti hf hl hx0 hxy) hb
    change (x-y)*d + y*envelope f l x - x*b < 0 at h
    have hy0 : 0 ≤ y := hy
    refine lt_of_le_of_lt (env_le (d:=((x-y)*d + y*envelope f l x)/x) ?_) ?_
    · intro t ht
      apply (le_div_iff₀ hx').mpr
      nlinarith only [mul_le_mul_of_nonneg_left (hf t ht) (sub_nonneg.mpr hxy),
        mul_le_mul_of_nonneg_left (trial hf hl hx0 ht) hy0]
    · exact (div_lt_iff₀ hx').mpr (by linarith)

def E (t : ℝ) := exp (-2*t)

theorem E_pos (t : ℝ) : 0 < E t := exp_pos _

theorem E_anti : StrictAnti E := by
  intro a b h
  exact exp_lt_exp.mpr (by linarith)

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

theorem E_small {s : ℝ} (hs : 0 < s) : E s < 1 := E_zero ▸ E_anti hs

theorem E_limit : Tendsto E atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))

def payoff (d k e t : ℝ) := d - k * E t / (1 + e * E t)
def marginal (k e t : ℝ) := 2*k * E t / (1 + e * E t)^2

theorem payoff_lim (d k e : ℝ) : Tendsto (payoff d k e) atTop (𝓝 d) := by
  simpa using! (tendsto_const_nhds (x:=d)).sub
    ((E_limit.const_mul k).div ((E_limit.const_mul e).const_add 1) (by simp))

theorem marginal_lim (k e : ℝ) : Tendsto (marginal k e) atTop (𝓝 0) := by
  simpa using! (E_limit.const_mul (2*k)).div (((E_limit.const_mul e).const_add 1).pow 2) (by simp)

end Wigner.Fock.Rate
