module
public import OpposingByParts
public import OpposingCutoffMultiplier
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Higher-order nonstationary integration building on the author's
exact OpposingByParts.once, rather than duplicating Lemma 6.2's
second-order Gram proof. Required in §§6.3,6.6–6.9. -/
noncomputable section
namespace Wigner.Opposing.Tube

open MeasureTheory Set Filter Real
open scoped Interval BigOperators ContDiff Topology

def ibpAux (r A : ℝ → ℂ) : ℕ → ℝ → ℂ :=
  Nat.rec A (fun _ F => deriv (fun x => r x*F x))

theorem ibpAux_smooth {r A : ℝ → ℂ} (hr : ContDiff ℝ ∞ r)
    (hA : ContDiff ℝ ∞ A) (n : ℕ) : ContDiff ℝ ∞ (ibpAux r A n) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    exact (contDiff_infty_iff_deriv.mp (hr.mul ih)).2

theorem ibpAux_vanish {r A : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S)
    (hA : ∀ x ∉ S, A x = 0) (n : ℕ) :
    ∀ x ∉ S, ibpAux r A n x = 0 := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    intro x hx
    have he : (fun y => r y*ibpAux r A n y) =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
      rw [ih y hy,mul_zero]
    change deriv (fun y => r y*ibpAux r A n y) x = 0
    rw [he.deriv_eq,deriv_const]

/-- Exact arbitrary-order repeated integration by parts with compact
amplitude support. No division by the oscillation parameter is needed
for the identity itself. -/
theorem ibpAux_identity {a b : ℝ} {z : ℂ} {E E' r A : ℝ → ℂ}
    {S : Set ℝ} (hS : IsClosed S) (haS : a ∉ S) (hbS : b ∉ S)
    (hA0 : ∀ x ∉ S, A x = 0) (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A)
    (hE : ∀ x ∈ [[a,b]], HasDerivAt E (E' x) x)
    (hi : IntervalIntegrable E' volume a b)
    (hm : ∀ x ∈ [[a,b]], r x*E' x=z*E x) (n : ℕ) :
    z^n*(∫ x in a..b, A x*E x) =
      (-1:ℂ)^n*(∫ x in a..b, ibpAux r A n x*E x) := by
  induction n with
  | zero => simp [ibpAux]
  | succ n ih =>
    let F := ibpAux r A n
    have hF := ibpAux_smooth hr hA n
    have hD := (hr.mul hF).differentiable (by simp)
    have hd (x : ℝ) (_hx : x ∈ [[a,b]]) :
        HasDerivAt (fun y => r y*F y) (ibpAux r A (n+1) x) x :=
      (hD x).hasDerivAt
    have hI : IntervalIntegrable (ibpAux r A (n+1)) volume a b :=
      (ibpAux_smooth hr hA (n+1)).continuous.intervalIntegrable _ _
    have hstep := Flandrin.OpposingByParts.once hE hi hm hd hI
      (ibpAux_vanish hS hA0 n a haS) (ibpAux_vanish hS hA0 n b hbS)
    calc
      _ = z*(z^n*(∫ x in a..b, A x*E x)) := by rw [pow_succ]; ring
      _ = z*((-1:ℂ)^n*(∫ x in a..b, F x*E x)) := by rw [ih]
      _ = (-1:ℂ)^n*(z*(∫ x in a..b, F x*E x)) := by ring
      _ = _ := by rw [hstep,pow_succ]; ring

/-- Uniform explicit bound on all iterated amplitude derivatives used
by the arbitrary-order identity. This turns original reciprocal and
amplitude derivative bounds into repeated-integration cost, not a
hypothesis on the already-integrated oscillatory expression. -/
theorem ibpAux_jet_bound {r A : ℝ → ℂ} (hr : ContDiff ℝ ∞ r)
    (hA : ContDiff ℝ ∞ A) {B C p : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (N : ℕ) (x : ℝ)
    (hR : ∀ j : ℕ, j ≤ N → ‖iteratedDeriv j r x‖ ≤ B)
    (hJ : ∀ j : ℕ, j ≤ N → ‖iteratedDeriv j A x‖ ≤ C*p^j)
    (n k : ℕ) (hNk : n+k ≤ N) :
    ‖iteratedDeriv k (ibpAux r A n) x‖ ≤
      C*(B*2^N)^n*p^(n+k) := by
  induction n generalizing k with
  | zero => simpa [ibpAux] using hJ k (by simpa using hNk)
  | succ n ih =>
    let F := ibpAux r A n
    have hF := ibpAux_smooth hr hA n
    have hr' : ContDiffAt ℝ (k+1) r x :=
      (hr.of_le (by simp : ((k+1:ℕ):WithTop ℕ∞) ≤ ∞)).contDiffAt
    have hF' : ContDiffAt ℝ (k+1) F x :=
      (hF.of_le (by simp : ((k+1:ℕ):WithTop ℕ∞) ≤ ∞)).contDiffAt
    change ‖iteratedDeriv k (deriv (fun y => r y*F y)) x‖ ≤ _
    rw [← iteratedDeriv_succ',iteratedDeriv_fun_mul hr' hF']
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    have hC0 : 0 ≤ C*(B*2^N)^n := by positivity
    have hK : k+1 ≤ N := by omega
    calc
      _ ≤ ∑ i ∈ Finset.range (k+2),
        ‖((k+1).choose i : ℂ)*iteratedDeriv i r x*iteratedDeriv (k+1-i) F x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (k+2),
        ((k+1).choose i : ℝ) * (B*(C*(B*2^N)^n*p^(n+k+1))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ k+1 := by rw [Finset.mem_range] at hi; omega
        have hR' := hR i (hi'.trans hK)
        have hFbound := ih (k+1-i) (by omega)
        have hp' := pow_le_pow_right₀ hp (show n+(k+1-i) ≤ n+k+1 by omega)
        have hFbound' := hFbound.trans (mul_le_mul_of_nonneg_left hp' hC0)
        rw [norm_mul,norm_mul,Complex.norm_natCast,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hR' hFbound' (norm_nonneg _) hB) (Nat.cast_nonneg _)
      _ = (2:ℝ)^(k+1)*(B*(C*(B*2^N)^n*p^(n+k+1))) := by
        rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
        norm_num
      _ ≤ (2:ℝ)^N*(B*(C*(B*2^N)^n*p^(n+k+1))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hK) (by positivity)
      _ = C*(B*2^N)^(n+1)*p^(n+1+k) := by
        rw [pow_succ,show n+1+k=n+k+1 by omega]
        ring

/-- Literal arbitrary-order nonstationary-integral decay. The reciprocal
is the actual normalized phase derivative inverse on the integration
interval. Smooth support and derivative jets are the analytic inputs
that are supplied by normalized cutoffs and damping in the tube bands. -/
theorem arbitrary_nonstationary {a b L B C p : ℝ} {θ d : ℝ → ℝ}
    {r A : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S) (haS : a ∉ S) (hbS : b ∉ S)
    (hA0 : ∀ x ∉ S, A x = 0) (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 1 ≤ p) (hL : L ≠ 0)
    (hθ : ∀ x ∈ [[a,b]], HasDerivAt θ (L*d x) x)
    (hm : ∀ x ∈ [[a,b]], r x*(d x:ℂ)=1)
    (N : ℕ)
    (hR : ∀ x ∈ [[a,b]], ∀ j ≤ N, ‖iteratedDeriv j r x‖ ≤ B)
    (hJ : ∀ x ∈ [[a,b]], ∀ j ≤ N, ‖iteratedDeriv j A x‖ ≤ C*p^j) :
    ‖∫ x in a..b, A x*Flandrin.OpposingCutoff.wave (θ x)‖ ≤
      C*(B*2^N)^N*p^N*|b-a|/|L|^N := by
  let E (x : ℝ) := Flandrin.OpposingCutoff.wave (θ x)
  let E' (x : ℝ) := E x * ((L*d x:ℝ):ℂ)*Complex.I
  let z : ℂ := (L:ℂ)*Complex.I
  have hE (x : ℝ) (hx : x ∈ [[a,b]]) : HasDerivAt E (E' x) x := by
    unfold E E' Flandrin.OpposingCutoff.wave
    convert ((hθ x hx).ofReal_comp.mul_const Complex.I).cexp using 1;
      simp [E,Flandrin.OpposingCutoff.wave,mul_comm,mul_left_comm]
  have hθc : ContinuousOn θ [[a,b]] := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn d [[a,b]] := by
    -- The reciprocal is smooth; on the interval d equals Re(r⁻¹).
    have hr0 (x : ℝ) (hx : x ∈ [[a,b]]) : r x ≠ 0 := by
      intro h
      simpa [h] using hm x hx
    have hi (x : ℝ) (hx : x ∈ [[a,b]]) : d x = (r x)⁻¹.re := by
      have hh : (d x:ℂ)=(r x)⁻¹ := by
        calc
          _ = (r x)⁻¹*(r x*(d x:ℂ)) := by rw [← mul_assoc,inv_mul_cancel₀ (hr0 x hx),one_mul]
          _ = _ := by rw [hm x hx,mul_one]
      simpa only [Complex.ofReal_re] using congrArg Complex.re hh
    exact ((Complex.continuous_re.comp_continuousOn
      (hr.continuous.continuousOn.inv₀ hr0))).congr hi
  have hIc : ContinuousOn E' [[a,b]] := by
    unfold E' E
    exact ((Flandrin.OpposingCutoff.wave_continuous.comp_continuousOn hθc).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hd))).mul continuousOn_const
  have hstep (x : ℝ) (hx : x ∈ [[a,b]]) : r x*E' x=z*E x := by
    unfold E' z
    push_cast
    calc
      _ = (r x*(d x:ℂ))*((L:ℂ)*Complex.I*E x) := by ring
      _ = _ := by rw [hm x hx,one_mul]
  have hId := ibpAux_identity hS haS hbS hA0 hr hA hE hIc.intervalIntegrable hstep N
  have hnorm : ‖z‖=|L| := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  have hnE (x : ℝ) : ‖E x‖=1 := Flandrin.OpposingCutoff.norm_wave _
  have haux (x : ℝ) (hx : x ∈ [[a,b]]) :
      ‖ibpAux r A N x * E x‖ ≤ C*(B*2^N)^N*p^N := by
    rw [norm_mul,hnE,mul_one]
    simpa only [iteratedDeriv_zero,Nat.add_zero] using
      ibpAux_jet_bound hr hA hB hC hp N x (hR x hx) (hJ x hx) N 0 (by omega)
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => haux x (uIoc_subset_uIcc hx))
  have hnormId := congrArg norm hId
  simp only [norm_mul,norm_pow,hnorm,norm_neg,norm_one,one_pow,one_mul] at hnormId
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hL) _)).mpr
  calc
    _ = |L|^N*‖∫ x in a..b, A x*E x‖ := mul_comm _ _
    _ = ‖∫ x in a..b, ibpAux r A N x*E x‖ := hnormId
    _ ≤ _ := hInt

#print axioms ibpAux_identity
#print axioms ibpAux_jet_bound
#print axioms arbitrary_nonstationary

end Wigner.Opposing.Tube
