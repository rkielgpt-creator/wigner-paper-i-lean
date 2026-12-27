module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
def poleStep (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  -f t+2*a*∫ u in (0:ℝ)..t, Real.exp (-(a*(t-u)))*f u
def cascade : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ :=
  Nat.rec (motive := fun n => (Fin n → ℝ) → ℝ → ℝ) (fun _ _ => 1)
    (fun _ prev a => poleStep (a 0) (prev (a ∘ Fin.succ)))
theorem cascade_rec_zero (a : Fin 0 → ℝ) (t : ℝ) : cascade 0 a t = 1 := rfl
theorem cascade_rec_succ (n : ℕ) (a : Fin (n+1) → ℝ) (t : ℝ) :
    cascade (n+1) a t = poleStep (a 0) (cascade n (a ∘ Fin.succ)) t := rfl
/-- Physical continuous-time real-pole all-pass cascade, jointly continuous in
every labeled rate and threshold, including equal rates. No divided differences
and no uniform pole-separation hypothesis. -/
theorem cascade_continuous (n : ℕ) : Continuous (fun p : (Fin n → ℝ) × ℝ => cascade n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let tail (a : Fin (n+1) → ℝ) := a ∘ Fin.succ
    have ht : Continuous tail := continuous_pi fun j => continuous_apply _
    have h1 : Continuous (fun p : (Fin (n+1) → ℝ) × ℝ => cascade n (tail p.1) p.2) :=
      ih.comp ((ht.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous (fun p : ((Fin (n+1) → ℝ) × ℝ) × ℝ => cascade n (tail p.1.1) p.2) :=
      ih.comp ((ht.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
    have h3 : Continuous fun p : (Fin (n+1) → ℝ) × ℝ => ∫ u in (0:ℝ)..p.2,
        Real.exp (-(p.1 0*(p.2-u)))*cascade n (tail p.1) u := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
      exact (by fun_prop : Continuous (fun p : ((Fin (n+1) → ℝ) × ℝ) × ℝ =>
        Real.exp (-(p.1.1 0*(p.1.2-p.2))))).mul h2
    change Continuous (fun p : (Fin (n+1) → ℝ) × ℝ => -cascade n (tail p.1) p.2 + _)
    exact h1.neg.add ((continuous_const.mul ((continuous_apply 0).comp continuous_fst)).mul h3)
theorem eventually_distinct_perturb {n : ℕ} (a : Fin n → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.Injective (fun i => a i+ε*(i.val:ℝ)) := by
  have H (i j : Fin n) : ∀ᶠ ε : ℝ in 𝓝[>] 0, i ≠ j → a i+ε*(i.val:ℝ) ≠ a j+ε*(j.val:ℝ) := by
    by_cases hij : i=j
    · simp [hij]
    by_cases ha : a i=a j
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro _ he; rw [ha,add_right_inj] at he
      have hmul : (i.val:ℝ)=(j.val:ℝ) := mul_left_cancel₀ (ne_of_gt hε) he
      exact hij (Fin.ext (by exact_mod_cast hmul))
    · have h : Tendsto (fun ε:ℝ => (a i+ε*(i.val:ℝ))-(a j+ε*(j.val:ℝ))) (𝓝[>]0) (𝓝 (a i-a j)) := by
        have hc : Continuous (fun ε:ℝ => (a i+ε*(i.val:ℝ))-(a j+ε*(j.val:ℝ))) := by fun_prop
        simpa using (hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
      filter_upwards [h.eventually_ne (sub_ne_zero.mpr ha)] with ε he
      exact fun _ => sub_ne_zero.mp he
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (H i))] with ε hε
  intro i j he
  by_contra hij
  exact hε i j hij he
/-- A distinct-pole estimate for the *actual causal system*, once supplied,
extends to all repeated positive poles. The response is not defined by a
singular normalizer at repeated poles. -/
theorem cascade_confluence {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (t : ℝ)
    (distinct_bound : ∀ b : Fin n → ℝ, (∀ i,0<b i) → Function.Injective b → |cascade n b t|≤1) :
    |cascade n a t| ≤ 1 := by
  let b (ε:ℝ) (i:Fin n) := a i+ε*(i.val:ℝ)
  have hc : Continuous (fun ε => |cascade n (b ε) t|) :=
    ((cascade_continuous n).comp ((continuous_pi (fun i => by fun_prop)).prodMk continuous_const)).abs
  have hl : Tendsto (fun ε => |cascade n (b ε) t|) (𝓝[>]0) (𝓝 |cascade n a t|) := by
    simpa [b] using (hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto hl
  filter_upwards [eventually_distinct_perturb a,self_mem_nhdsWithin] with ε hd hε
  exact distinct_bound (b ε) (fun i => add_pos_of_pos_of_nonneg (ha i) (mul_nonneg (le_of_lt hε) (by positivity))) hd
#print axioms cascade_continuous
#print axioms cascade_confluence
end
end Flandrin
