module
public import CarrierDyadicGrowthDot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.BorelCaratheodory

@[expose] public section

/-!
# The actual normalized entire profiles from (3.6)

Paper I pp.17–18. These are the physical scales A_n, X_n, δ_n
with τ_n=A_n δ_n, the entire functions F(X_n+δ_n z)/A_n, and
the compact real-axis bounds before the Montel argument.
SOURCE ONLY, no Montel or index conclusion yet.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex
open scoped Topology

def carrierRapidProfile (F : ℂ→ℂ) (X d A : ℝ) (z : ℂ) : ℂ :=
  F ((X:ℂ)+(d:ℂ)*z)/(A:ℂ)

theorem carrier_rapid_profile_differentiable {F : ℂ→ℂ}
    (hF : Differentiable ℂ F) (X d A : ℝ) :
    Differentiable ℂ (carrierRapidProfile F X d A) := by
  unfold carrierRapidProfile
  fun_prop

theorem carrier_real_value {F : ℂ→ℂ}
    (hr : ∀ t : ℝ, (F t).im=0) (t : ℝ) :
    F t = ((F t).re:ℂ) := Complex.ext rfl (by rw [hr,ofReal_im])

theorem carrier_rapid_profile_real {F : ℂ→ℂ}
    (hr : ∀ t : ℝ, (F t).im=0) (X d A t : ℝ) :
    carrierRapidProfile F X d A (t:ℂ)=
      (((F ((X+d*t:ℝ):ℂ)).re/A:ℝ):ℂ) := by
  unfold carrierRapidProfile
  rw [←Complex.ofReal_mul,←Complex.ofReal_add,carrier_real_value hr,Complex.ofReal_div,Complex.ofReal_re]

theorem carrier_rapid_profile_re (F : ℂ→ℂ) (X d A : ℝ) (z : ℂ) :
    (carrierRapidProfile F X d A z).re=(F ((X:ℂ)+(d:ℂ)*z)).re/A := by
  unfold carrierRapidProfile
  rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem carrier_rapid_profile_vertical {F : ℂ→ℂ}
    (hv : ∀ x y : ℝ,(F ((x:ℂ)+(y:ℂ)*I)).re≤(F x).re)
    (X d A : ℝ)(hA:0<A)(z:ℂ):
    (carrierRapidProfile F X d A z).re≤(carrierRapidProfile F X d A z.re).re:=by
  rw [carrier_rapid_profile_re,carrier_rapid_profile_re]
  apply div_le_div_of_nonneg_right _ hA.le
  have harg : (X:ℂ)+(d:ℂ)*z = ((X+d*z.re:ℝ):ℂ)+((d*z.im:ℝ):ℂ)*I:=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [harg,←Complex.ofReal_mul,←Complex.ofReal_add]
  exact hv _ _

/-- Actual lower displacement from the lookahead constraint. -/
theorem carrier_dyadic_advance_lower {x : ℕ→ℝ} (k n : ℕ)
    (hd : 0≤carrierDyadicWidth x k)
    (hlook : ∀ t : ℕ, 1≤t→t≤2*n+1→carrierDyadicWidth x k/2≤carrierDyadicWidth x (k+t))
    (m : ℕ)(hm:m≤2*n+2):
    (m:ℝ)*carrierDyadicWidth x k/2≤x (k+m)-x k:=by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmono := ih (by omega)
    have hstep : carrierDyadicWidth x k/2≤carrierDyadicWidth x (k+m):=by
      by_cases hz:m=0
      · subst m
        simp only [Nat.add_zero]
        linarith
      · exact hlook m (by omega) (by omega)
    rw [Nat.cast_succ]
    calc
      _=(m:ℝ)*carrierDyadicWidth x k/2+carrierDyadicWidth x k/2:=by ring
      _≤(x (k+m)-x k)+carrierDyadicWidth x (k+m):=add_le_add hmono hstep
      _=_:=by simp only [carrierDyadicWidth,Nat.add_assoc];ring

/-- The actual normalized entire sequence. Its bounds are eventual on
each real compact interval, which is all that the manuscript uses. -/
structure CarrierRapidFamily (F : ℂ→ℂ) where
  X : ℕ→ℝ
  d : ℕ→ℝ
  A : ℕ→ℝ
  d_pos : ∀ n, 0<d n
  A_pos : ∀ n, 0<A n
  tau_top : Tendsto (fun n=>A n*d n) atTop atTop
  value_zero : ∀ n, carrierRapidProfile F (X n) (d n) (A n) 0=1
  value_one : ∀ n, carrierRapidProfile F (X n) (d n) (A n) 1=2
  trace_nonneg : ∀ R:ℝ, 0≤R→∀ᶠ n in atTop,∀ t:ℝ, |t|≤R→
    0≤(carrierRapidProfile F (X n) (d n) (A n) t).re
  trace_monotone : ∀ R:ℝ, 0≤R→∀ᶠ n in atTop,∀ s t:ℝ, |s|≤R→|t|≤R→s≤t→
    (carrierRapidProfile F (X n) (d n) (A n) s).re≤
      (carrierRapidProfile F (X n) (d n) (A n) t).re
  trace_bound : ∀ R:ℝ, 0≤R→∃ M:ℝ,0<M∧∀ᶠ n in atTop,∀ t:ℝ, |t|≤R→
    (carrierRapidProfile F (X n) (d n) (A n) t).re≤M

theorem carrier_rapid_family_of_growth {F : ℂ→ℂ}
    (hF : Differentiable ℂ F) (hr : ∀ t:ℝ,(F t).im=0)
    (hf : ConvexOn ℝ univ (fun t:ℝ=>(F t).re))
    (hn : CarrierNoPolynomialTail (fun t:ℝ=>(F t).re)) :
    Nonempty (CarrierRapidFamily F) := by
  classical
  let f : ℝ→ℝ := fun t=>(F t).re
  have hfcont : Continuous f := continuous_re.comp (hF.continuous.comp continuous_ofReal)
  obtain ⟨a,m₀,x,k,ha,hfa,hmono,hx,hxm,hfx,hxu,hgood⟩:=
    carrier_dyadic_levels_good hfcont hf hn
  let A₀ : ℝ := (2:ℝ)^m₀
  let X (n:ℕ) := x (k n)
  let d (n:ℕ) := carrierDyadicWidth x (k n)
  let A (n:ℕ) := A₀*(2:ℝ)^(k n)
  let g (n:ℕ) := carrierRapidProfile F (X n) (d n) (A n)
  have hA₀ : 1≤A₀ := one_le_pow₀ (by norm_num)
  have hd (n:ℕ) : 0<d n := sub_pos.mpr (hxm (Nat.lt_succ_self _))
  have hA (n:ℕ) : 0<A n := by dsimp [A,A₀]; positivity
  have hAreal (n:ℕ) (t:ℝ) : (g n t).re=f (X n+d n*t)/A n:=by
    rw [show g n t=carrierRapidProfile F (X n) (d n) (A n) t from rfl,
      carrier_rapid_profile_real hr,Complex.ofReal_re] <;> rfl
  have hindex (n:ℕ) : n+1≤k n := (hgood n).1
  have hXtop : Tendsto X atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨j,hj⟩:=hxu R
    filter_upwards [eventually_ge_atTop j] with n hn'
    dsimp [X]
    exact hj.le.trans (hxm.monotone (by have h:=hindex n;omega))
  have htau : Tendsto (fun n=>A n*d n) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨N,hN⟩:=exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn'
    have hNn : (N:ℝ)≤(n:ℝ):=by exact_mod_cast hn'
    have hAmp:((n+1:ℕ):ℝ)≤(2:ℝ)^(k n)*d n:=(hgood n).2.2.1
    have hMul:(2:ℝ)^(k n)*d n≤A n*d n:=by
      dsimp [A]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_right hA₀ (show 0≤(2:ℝ)^(k n) by positivity)) (hd n).le
    have hR: R≤((n+1:ℕ):ℝ):=by push_cast;linarith
    exact hR.trans (hAmp.trans hMul)
  have hz (n:ℕ) : g n 0=1:=by
    rw [show (0:ℂ)=((0:ℝ):ℂ) by simp,show g n ((0:ℝ):ℂ)=carrierRapidProfile F (X n) (d n) (A n) ((0:ℝ):ℂ) from rfl,
      carrier_rapid_profile_real hr]
    have hh:f (X n)=A n:=hfx (k n)
    simp only [mul_zero,add_zero]
    change ((f (X n)/A n:ℝ):ℂ)=1
    rw [hh,div_self (hA n).ne']
    norm_num
  have ho (n:ℕ) : g n 1=2:=by
    rw [show (1:ℂ)=((1:ℝ):ℂ) by simp,show g n ((1:ℝ):ℂ)=carrierRapidProfile F (X n) (d n) (A n) ((1:ℝ):ℂ) from rfl,
      carrier_rapid_profile_real hr]
    simp only [mul_one]
    have he:X n+d n=x (k n+1):=by dsimp [X,d,carrierDyadicWidth];ring
    change ((f (X n+d n)/A n:ℝ):ℂ)=2
    rw [he,hfx,pow_succ]
    have hnum:A₀*((2:ℝ)^(k n)*2)=A n*2:=by dsimp [A];ring
    rw [hnum]
    have hdiv:A n*2/A n=2:=by have h := hA n; field_simp
    rw [hdiv]
    norm_num
  have hTail (R:ℝ)(_hR:0≤R):
      ∀ᶠ n in atTop,∀ t:ℝ,|t|≤R→a≤X n+d n*t:=by
    obtain ⟨N,hN⟩:=exists_nat_gt (2*R)
    filter_upwards [eventually_ge_atTop N,hXtop.eventually (eventually_ge_atTop (2*a))] with n hn' hX
    intro t ht
    have hcast:(N:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast (show N≤n+1 by omega)
    have hR' : 2*R≤((n+1:ℕ):ℝ):=hN.le.trans hcast
    have hSize:d n≤X n/((n+1:ℕ):ℝ):=(hgood n).2.1
    have hsize' := (le_div_iff₀ (by positivity : 0<((n+1:ℕ):ℝ))).mp hSize
    have hprod:=mul_le_mul_of_nonneg_right hR' (hd n).le
    have hlo:=mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (hd n).le
    nlinarith only [hsize',hprod,hlo,hX]
  have hnonneg (R:ℝ)(hR:0≤R):
      ∀ᶠ n in atTop,∀ t:ℝ,|t|≤R→0≤(g n t).re:=by
    filter_upwards [hTail R hR] with n hTailn
    intro t ht
    rw [hAreal]
    have h:=hmono.monotoneOn (show a∈Ici a from Set.mem_Ici.mpr le_rfl) (hTailn t ht) (hTailn t ht)
    exact div_nonneg (hfa.le.trans h) (hA n).le
  have hmon (R:ℝ)(hR:0≤R):
      ∀ᶠ n in atTop,∀ s t:ℝ,|s|≤R→|t|≤R→s≤t→(g n s).re≤(g n t).re:=by
    filter_upwards [hTail R hR] with n hTailn
    intro s t hs ht hst
    rw [hAreal,hAreal]
    apply div_le_div_of_nonneg_right _ (hA n).le
    exact hmono.monotoneOn (hTailn s hs) (hTailn t ht)
      (add_le_add_right (mul_le_mul_of_nonneg_left hst (hd n).le) _)
  have hbnd (R:ℝ)(hR:0≤R):∃ M:ℝ,0<M∧∀ᶠ n in atTop,∀ t:ℝ,|t|≤R→(g n t).re≤M:=by
    obtain ⟨m,hm⟩:=exists_nat_gt (2*R)
    refine ⟨(2:ℝ)^m,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop m,hTail R hR] with n hn' hTailn
    intro t ht
    have hLook:= (hgood n).2.2.2
    have hm' : m≤2*(n+1)+2:=by omega
    have hAdvance:=carrier_dyadic_advance_lower (k n) (n+1) (hd n).le hLook m hm'
    have hDt : d n*t≤(m:ℝ)*d n/2:=by
      have htR: t≤R:=(abs_le.mp ht).2
      have ht':2*t≤(m:ℝ):=by linarith
      have h:=mul_le_mul_of_nonneg_right ht' (hd n).le
      nlinarith only [h]
    have harg:X n+d n*t≤x (k n+m):=by
      change (m:ℝ)*d n/2≤x (k n+m)-X n at hAdvance
      linarith only [hDt,hAdvance]
    have hfr:=hmono.monotoneOn (hTailn t ht) (hx (k n+m)) harg
    rw [hfx,pow_add] at hfr
    rw [hAreal]
    apply (div_le_iff₀ (hA n)).mpr
    change f (X n+d n*t)≤(2:ℝ)^m*A n
    change f (X n+d n*t)≤A₀*((2:ℝ)^(k n)*(2:ℝ)^m) at hfr
    dsimp [A]
    convert hfr using 1 <;> ring
  exact ⟨⟨X,d,A,hd,hA,htau,hz,ho,hnonneg,hmon,hbnd⟩⟩

#print axioms carrier_rapid_profile_real
#print axioms carrier_rapid_profile_vertical
#print axioms carrier_dyadic_advance_lower
#print axioms carrier_rapid_family_of_growth
end Wigner.NegativeCorrection
