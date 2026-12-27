module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Ordinary Taylor coefficients of actual smooth one-variable
Banach-valued functions. The n! normalization converts the
checked Leibniz formula into the literal coefficient convolution.
In particular, t F'(t) has n-th coefficient n·F_n. These are
generic extraction lemmas, before any geometric Lie-group ODE
or singular-integral estimate is assumed. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def ordinaryTaylorCoeffDot (f : ℝ → E) (n : ℕ) : E :=
  (n.factorial:ℝ)⁻¹ • iteratedDeriv n f 0

@[simp]
theorem ordinaryTaylorCoeff_zero_dot (f : ℝ → E) :
    ordinaryTaylorCoeffDot f 0 = f 0 := by simp [ordinaryTaylorCoeffDot]

theorem ordinaryTaylorCoeff_congr_dot {f g : ℝ → E} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    ordinaryTaylorCoeffDot f n = ordinaryTaylorCoeffDot g n := by
  rw [ordinaryTaylorCoeffDot,ordinaryTaylorCoeffDot,h.iteratedDeriv_eq n]

theorem ordinaryTaylorCoeff_neg_dot (f : ℝ → E) (n : ℕ) :
    ordinaryTaylorCoeffDot (fun t => -f t) n = -ordinaryTaylorCoeffDot f n := by
  simp [ordinaryTaylorCoeffDot,iteratedDeriv_fun_neg]

theorem ordinaryTaylorCoeff_add_dot (f g : ℝ → E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ordinaryTaylorCoeffDot (fun t => f t + g t) n =
      ordinaryTaylorCoeffDot f n + ordinaryTaylorCoeffDot g n := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_add (hf.of_le (by simp)) (hg.of_le (by simp)),smul_add]

theorem paperFactorialChoose_inverse_dot (n k : ℕ) (hk : k ≤ n) :
    (n.factorial:ℝ)⁻¹ * (n.choose k:ℝ) =
      (k.factorial:ℝ)⁻¹ * ((n-k).factorial:ℝ)⁻¹ := by
  have h : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk' : (k.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn' : ((n-k).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn,hk',hn']
  exact h

/-- Actual normalized Leibniz formula for real scalar
multiplication of a Banach-valued curve. -/
theorem ordinaryTaylorCoeff_smul_dot (f : ℝ → ℝ) (g : ℝ → E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ordinaryTaylorCoeffDot (fun t => f t • g t) n =
      ∑ k ∈ range (n+1), ordinaryTaylorCoeffDot f k • ordinaryTaylorCoeffDot g (n-k) := by
  have h : iteratedDeriv n (fun t => f t • g t) 0 =
      ∑ k ∈ range (n+1), n.choose k • iteratedDeriv k f 0 • iteratedDeriv (n-k) g 0 := by
    have he : (fun t => f t • g t) = f • g := by
      funext t
      exact (Pi.smul_apply' t f g).symm
    rw [he]
    simpa only [iteratedDerivWithin_univ] using
      (iteratedDerivWithin_smul (hx:=Set.mem_univ (0:ℝ)) (h:=uniqueDiffOn_univ)
        (hf.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffWithinAt
        (hg.of_le (by simp : (n:ℕ∞ω) ≤ ∞)).contDiffWithinAt)
  unfold ordinaryTaylorCoeffDot
  rw [h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  calc
    _ = ((n.factorial:ℝ)⁻¹*(n.choose k:ℝ)) •
          (iteratedDeriv k f 0 • iteratedDeriv (n-k) g 0) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    _ = ((k.factorial:ℝ)⁻¹*((n-k).factorial:ℝ)⁻¹) •
          (iteratedDeriv k f 0 • iteratedDeriv (n-k) g 0) := by
      rw [paperFactorialChoose_inverse_dot n k hk']
    _ = _ := by
      simp only [smul_eq_mul,smul_smul]
      congr 1
      ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Actual ordinary coefficient convolution for a noncommutative
normed algebra, with the order of factors unchanged. -/
theorem ordinaryTaylorCoeff_mul_dot (f g : ℝ → 𝔸) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ordinaryTaylorCoeffDot (fun t => f t*g t) n =
      ∑ k ∈ range (n+1), ordinaryTaylorCoeffDot f k * ordinaryTaylorCoeffDot g (n-k) := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp : (n:ℕ∞ω) ≤ ∞))
    (hg.of_le (by simp : (n:ℕ∞ω) ≤ ∞)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  have hcast (m : ℕ) (a : 𝔸) : (m:𝔸)*a = (m:ℝ) • a := by
    rw [Algebra.smul_def,map_natCast]
  calc
    _ = ((n.factorial:ℝ)⁻¹*(n.choose k:ℝ)) •
          (iteratedDeriv k f 0 * iteratedDeriv (n-k) g 0) := by
      rw [hcast,smul_mul_assoc,smul_smul]
    _ = ((k.factorial:ℝ)⁻¹*((n-k).factorial:ℝ)⁻¹) •
          (iteratedDeriv k f 0 * iteratedDeriv (n-k) g 0) := by
      rw [paperFactorialChoose_inverse_dot n k hk']
    _ = _ := by rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem ordinaryTaylorCoeff_deriv_dot (f : ℝ → E) (n : ℕ) :
    ordinaryTaylorCoeffDot (deriv f) n = ((n+1:ℕ):ℝ) • ordinaryTaylorCoeffDot f (n+1) := by
  unfold ordinaryTaylorCoeffDot
  rw [← iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,smul_smul]
  congr 1
  have h₁ : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp [h₁,h₂]

theorem ordinaryTaylorCoeff_id_dot (n : ℕ) :
    ordinaryTaylorCoeffDot (fun t : ℝ => t) n = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst n
    simp [ordinaryTaylorCoeffDot,iteratedDeriv_fun_id_zero]
  · simp [ordinaryTaylorCoeffDot,iteratedDeriv_fun_id_zero,hn]

/-- The t∂t multiplier in the precise adjoint ODE. -/
theorem ordinaryTaylorCoeff_radial_dot (f : ℝ → E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) :
    ordinaryTaylorCoeffDot (fun t => t • deriv f t) n = (n:ℝ) • ordinaryTaylorCoeffDot f n := by
  have hD : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  rw [ordinaryTaylorCoeff_smul_dot (fun t : ℝ => t) (deriv f) n contDiffAt_id hD]
  cases n with
  | zero => simp [ordinaryTaylorCoeff_id_dot]
  | succ k =>
    rw [Finset.sum_eq_single 1]
    · rw [ordinaryTaylorCoeff_id_dot,ite_eq_left rfl,one_smul,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,
        ordinaryTaylorCoeff_deriv_dot]
    · intro j hj hne
      simp [ordinaryTaylorCoeff_id_dot,hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Continuous linear maps commute with ordinary Taylor
coefficients. The local germ proof uses only finitely many
derivatives of f at the current order. -/
theorem paperIteratedDeriv_clm_comp_dot (L : E →L[ℝ] F) :
    ∀ (n : ℕ) (f : ℝ → E) (x : ℝ), ContDiffAt ℝ n f x →
      iteratedDeriv n (fun t => L (f t)) x = L (iteratedDeriv n f x) := by
  intro n
  induction n with
  | zero => intro f x hf; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro f x hf
    have he : deriv (fun t => L (f t)) =ᶠ[𝓝 x] (fun t => L (deriv f t)) := by
      filter_upwards [hf.eventually (by simp)] with t ht
      have hD := ht.differentiableAt (by positivity)
      exact (L.hasFDerivAt.comp_hasDerivAt t hD.hasDerivAt).deriv
    have hf' : ContDiffAt ℝ n (deriv f) x := hf.derivWithin (by simp [Nat.cast_succ])
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq n]
    exact ih (deriv f) x hf'

theorem ordinaryTaylorCoeff_clm_comp_dot (L : E →L[ℝ] F) (f : ℝ → E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f 0) :
    ordinaryTaylorCoeffDot (fun t => L (f t)) n = L (ordinaryTaylorCoeffDot f n) := by
  unfold ordinaryTaylorCoeffDot
  rw [paperIteratedDeriv_clm_comp_dot L n f 0 (hf.of_le (by simp)),map_smul]

#print axioms ordinaryTaylorCoeff_congr_dot
#print axioms ordinaryTaylorCoeff_neg_dot
#print axioms ordinaryTaylorCoeff_add_dot
#print axioms paperFactorialChoose_inverse_dot
#print axioms ordinaryTaylorCoeff_smul_dot
#print axioms ordinaryTaylorCoeff_mul_dot
#print axioms ordinaryTaylorCoeff_deriv_dot
#print axioms ordinaryTaylorCoeff_radial_dot
#print axioms ordinaryTaylorCoeff_clm_comp_dot
end Wigner.SupplementPV.AnalyticWordControlDot
