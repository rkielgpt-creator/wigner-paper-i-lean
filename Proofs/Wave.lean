module
public import ZExact
public import ZLap
public import Point
public import ProbBound

@[expose] public section
namespace Flandrin
open Set Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
/-- Signed all-pass step function in explicit Cauchy-deletion coordinates.
All simple poles are positive and pairwise distinct in the theorems. -/
def simpleWave {n : ℕ} (a : Fin (n+1) → ℝ) (t : ℝ) : ℝ :=
  ((-1:ℝ)^(n+1)*Zprod (List.ofFn a)+
    2*∑ i, (-1:ℝ)^i.val * (1-Real.exp (-(a i*t))) *
      Zprod (List.ofFn (a ∘ i.succAbove)))/Zprod (List.ofFn a)
theorem simpleWave_clock {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a)
    (t : ℝ) (ht : 0≤t) : simpleWave a t = Zparity a t / Zclock a := by
  unfold simpleWave
  rw [Zparity_formula a ha t ht,Zclock_eq_product a ha hd]
  simp_rw [Zclock_eq_product (a ∘ _) (fun _ => ha _) (hd.comp Fin.succAbove_right_injective)]
theorem simpleWave_bound {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a)
    (t : ℝ) (ht : 0≤t) : |simpleWave a t| ≤ 1 := by
  rw [simpleWave_clock a ha hd t ht]
  exact expVector_parity_bound a ha t
theorem Zclock_new_product {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a)
    (s : ℝ) (hs : 0<s) : Zclock (Fin.cons s a) = Zprod (s::List.ofFn a) := by
  rw [Zclock_rec a ha s hs,tuple_product_rec a ha hd s hs,Zclock_eq_product a ha hd]
  simp_rw [Zclock_eq_product (a ∘ _) (fun _ => ha _) (hd.comp Fin.succAbove_right_injective)]
/-- Genuine (nonformal) Laplace integral for the same bounded waveform.
No spectral parameter exclusion (s may equal a rate). -/
theorem simpleWave_laplace {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a)
    (s : ℝ) (hs : 0<s) :
    s*(∫ t in Ioi (0:ℝ), Real.exp (-(s*t))*simpleWave a t) = ∏ i,(a i-s)/(a i+s) := by
  have hN : Zclock a ≠ 0 := by
    rw [Zclock_eq_product a ha hd]
    exact Zprod_positive_ne _ (by intro x hx; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx; exact ha i) (List.nodup_ofFn.mpr hd)
  have hL := Zclock_laplace a ha s hs
  change Zclock (Fin.cons s a) = ∫ t in Ioi (0:ℝ), s*Real.exp (-(s*t))*Zparity a t at hL
  calc
    _ = (∫ t in Ioi (0:ℝ), s*Real.exp (-(s*t))*Zparity a t)/Zclock a := by
      rw [←integral_const_mul,←integral_div]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [simpleWave_clock a ha hd t ht.le]
      ring
    _ = _ := by
      rw [←hL,Zclock_new_product a ha hd s hs,Zclock_eq_product a ha hd]
      rw [Zclock_eq_product a ha hd] at hN
      change gapRow s (List.ofFn a)*Zprod (List.ofFn a)/Zprod (List.ofFn a) = _
      rw [mul_div_cancel_right₀ _ hN]
      simp only [gapRow,List.map_ofFn,List.prod_ofFn,Function.comp_apply,dGap]
#print axioms simpleWave_bound
#print axioms simpleWave_laplace
end
end Flandrin
