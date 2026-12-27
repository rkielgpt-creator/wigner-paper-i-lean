module
public import CarrierDyadicLevelsDot

@[expose] public section

/-!
# Relative widths cannot stay bounded away from zero

Paper I, p.17, the polynomial-growth contradiction preceding (3.6).
The proof uses only elementary geometric growth and the interval
between two successive true inverse levels. SOURCE ONLY.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set

private theorem carrier_bernoulli (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    1+(m:ℝ)*c ≤ (1+c)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0≤1+c by linarith)
    have hnon := mul_nonneg (show 0≤(m:ℝ) by positivity) (sq_nonneg c)
    nlinarith only [h,hnon]

theorem carrier_dyadic_arbitrary_small {f : ℝ → ℝ} {a A : ℝ} {x : ℕ → ℝ}
    (hf : ConvexOn ℝ univ f) (hn : CarrierNoPolynomialTail f)
    (ha : 1≤a) (hA : 1≤A) (hmono : StrictMonoOn f (Ici a))
    (hx : ∀ j, a≤x j) (hxmono : StrictMono x)
    (hfx : ∀ j, f (x j)=A*(2:ℝ)^j)
    (hxu : ∀ R : ℝ, ∃ j, R<x j)
    (n : ℕ) (hnpos : 0<n) (N : ℕ) :
    ∃ j≥N, carrierDyadicWidth x j≤x j/(n:ℝ) := by
  classical
  by_contra! hbad
  let c : ℝ := 1/(n:ℝ)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnpos
  have hc : 0<c := by dsimp [c]; positivity
  have hB : 2≤(1+c)^n := by
    have h := carrier_bernoulli c hc.le n
    have he : 1+(n:ℝ)*c=2 := by dsimp [c]; field_simp <;> ring
    rw [he] at h
    exact h
  have hrec (j : ℕ) (hj : N≤j) : (1+c)*x j≤x (j+1) := by
    have h:=hbad j hj
    change x j/(n:ℝ)<x (j+1)-x j at h
    have he : (1+c)*x j=x j+x j/(n:ℝ) := by dsimp [c]; ring
    rw [he]
    linarith
  have geom (m : ℕ) : (1+c)^m≤x (N+m) := by
    induction m with
    | zero => simpa using ha.trans (hx N)
    | succ m ih =>
      calc
        _ = (1+c)*(1+c)^m := by rw [pow_succ,mul_comm]
        _ ≤ (1+c)*x (N+m) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := by simpa [Nat.add_assoc] using hrec (N+m) (Nat.le_add_right _ _)
  have powerbound (m : ℕ) : (2:ℝ)^m≤(x (N+m))^n := by
    calc
      _ ≤ ((1+c)^n)^m := pow_le_pow_left₀ (by norm_num) hB m
      _ = ((1+c)^m)^n := by rw [←pow_mul,Nat.mul_comm n m,pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (geom m) n
  let C : ℝ := max (max (f 0) (f (x N))) (A*(2:ℝ)^(N+1)) + 1
  have hApos : 0<A := by linarith
  have hCX : A*(2:ℝ)^(N+1)≤C := by
    dsimp [C]; linarith [le_max_right (max (f 0) (f (x N))) (A*(2:ℝ)^(N+1))]
  have hC : 0<C := (by positivity : 0<A*(2:ℝ)^(N+1)).trans_le hCX
  obtain ⟨u,hu,hfu⟩ := hn C n hC
  have hupper : f u≤C*(1+u)^n := by
    by_cases hpos : x N≤u
    · have he : ∃ t : ℕ, u<x (N+t) := by
        obtain ⟨t,ht⟩ := hxu u
        exact ⟨t,ht.trans_le (hxmono.monotone (Nat.le_add_left _ _))⟩
      let q := Nat.find he
      have hq : u<x (N+q) := Nat.find_spec he
      have hq0 : q≠0 := by
        intro h
        rw [h,add_zero] at hq
        exact (not_lt_of_ge hpos) hq
      let m := q-1
      have hm : m<q := by dsimp [m]; omega
      have hmq : m+1=q := by dsimp [m]; omega
      have hleft : x (N+m)≤u := le_of_not_gt (Nat.find_min he hm)
      have hright : u<x (N+(m+1)) := by rw [hmq]; exact hq
      have hau : a≤u := (hx N).trans hpos
      have hupper' := hmono.monotoneOn hau (hx (N+(m+1))) hright.le
      rw [hfx,show N+(m+1)=(N+1)+m by omega,pow_add] at hupper'
      have hmPow : (2:ℝ)^m≤(1+u)^n :=
        (powerbound m).trans (pow_le_pow_left₀ (by linarith [ha,hx (N+m)]) (by linarith) _)
      calc
        _≤A*((2:ℝ)^(N+1)*(2:ℝ)^m):=hupper'
        _=(A*(2:ℝ)^(N+1))*(2:ℝ)^m:=by ring
        _≤C*(2:ℝ)^m:=mul_le_mul_of_nonneg_right hCX (by positivity)
        _≤_:=mul_le_mul_of_nonneg_left hmPow hC.le
    · have hmem : u∈segment ℝ (0:ℝ) (x N) := by
        rw [segment_eq_Icc (by linarith [ha,hx N])]
        exact ⟨hu,le_of_lt (lt_of_not_ge hpos)⟩
      have hh := hf.le_on_segment (mem_univ _) (mem_univ _) hmem
      have hFC : max (f 0) (f (x N))≤C := by
        dsimp [C]; linarith [le_max_left (max (f 0) (f (x N))) (A*(2:ℝ)^(N+1))]
      have hpow : 1≤(1+u)^n := one_le_pow₀ (by linarith)
      exact (hh.trans hFC).trans (by simpa using mul_le_mul_of_nonneg_left hpow hC.le)
  exact (not_lt_of_ge hupper) hfu

/-- The manuscript's three conditions with genuine inverse levels. -/
theorem carrier_dyadic_levels_good {f : ℝ → ℝ}
    (hcont : Continuous f) (hf : ConvexOn ℝ univ f)
    (hn : CarrierNoPolynomialTail f) :
    ∃ (a : ℝ) (m₀ : ℕ) (x : ℕ→ℝ) (k : ℕ→ℕ),
      1≤a ∧ 0<f a ∧ StrictMonoOn f (Ici a) ∧
      (∀ j, a≤x j) ∧ StrictMono x ∧
      (∀ j, f (x j)=(2:ℝ)^m₀*(2:ℝ)^j) ∧
      (∀ R : ℝ, ∃ j, R<x j) ∧
      ∀ n : ℕ, n+1≤k n ∧
        carrierDyadicWidth x (k n)≤x (k n)/((n+1:ℕ):ℝ) ∧
        ((n+1:ℕ):ℝ)≤(2:ℝ)^(k n)*carrierDyadicWidth x (k n) ∧
        ∀ t : ℕ, 1≤t→t≤2*(n+1)+1→
          carrierDyadicWidth x (k n)/2≤carrierDyadicWidth x (k n+t) := by
  classical
  obtain ⟨a,m₀,x,ha,hfa,hmono,hx,hxm,hfx,hxu,hdouble⟩:=
    carrier_dyadic_inverse_levels hcont hf hn
  have hsmall (n : ℕ) (hnpos : 0<n) (N : ℕ) :=
    carrier_dyadic_arbitrary_small hf hn ha (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hmono hx hxm hfx hxu n hnpos N
  have hgood (n : ℕ) := carrier_dyadic_good_index (fun j=>ha.trans (hx j))
    hxm.monotone hxu hdouble hsmall (n+1) (n+1) (Nat.succ_pos _)
  choose k hk using hgood
  exact ⟨a,m₀,x,k,ha,hfa,hmono,hx,hxm,hfx,hxu,hk⟩

#print axioms carrier_dyadic_arbitrary_small
#print axioms carrier_dyadic_levels_good
end Wigner.NegativeCorrection
