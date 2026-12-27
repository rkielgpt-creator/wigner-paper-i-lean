module
public import ResidueStep
public import StepODE

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
def setWaveDeriv (S : Finset ℝ) (t : ℝ) := 2*∑ i∈S, i*(rateResidue S i*Real.exp (-(i*t)))
theorem setWave_deriv (S : Finset ℝ) (t : ℝ) : HasDerivAt (setWave S) (setWaveDeriv S t) t := by
  let J (i : ℝ) (v:ℝ) := rateResidue S i*Real.exp (-(i*v))
  have h (i:ℝ) : HasDerivAt (J i) (-(i * J i t)) t := by
    have hh := ((((hasDerivAt_id t).const_mul i).neg.exp).const_mul (rateResidue S i))
    convert! hh using 1 <;> dsimp [J] <;> ring
  have hS := (HasDerivAt.fun_sum (u:=S) fun i _ => h i).const_mul 2
  have H := (hasDerivAt_const t (1:ℝ)).sub hS
  convert! H using 1
  simp [setWaveDeriv,J]
theorem residue_insert_old (S : Finset ℝ) (a i : ℝ) (ha : a∉S) (hi : i∈S) :
    (a-i)*rateResidue (insert a S) i = (a+i)*rateResidue S i := by
  have han : a≠i := fun h => ha (h ▸ hi)
  have he : (insert a S).erase i = insert a (S.erase i) := by
    ext k; by_cases h : k=a <;> simp [h,han]
  have hnot : a ∉ S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
  unfold rateResidue
  rw [he,Finset.prod_insert hnot]
  field_simp [sub_ne_zero.mpr han]
theorem insert_wave_ode (S : Finset ℝ) (a : ℝ) (ha : a∉S) (t : ℝ) :
    setWaveDeriv (insert a S) t+a*setWave (insert a S) t =
      a*setWave S t-setWaveDeriv S t := by
  let v (T:Finset ℝ) (i:ℝ) := rateResidue T i*Real.exp (-(i*t))
  have L (T:Finset ℝ) : setWaveDeriv T t+a*setWave T t =
      a+2*∑ i∈T, (i-a)*v T i := by
    unfold setWaveDeriv setWave
    dsimp [v]; simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  have R : a*setWave S t-setWaveDeriv S t = a-2*∑ i∈S, (a+i)*v S i := by
    unfold setWave setWaveDeriv
    dsimp [v]; simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum]; ring
  rw [L,R,Finset.sum_insert ha,sub_self,zero_mul,zero_add]
  have h (i : ℝ) (hi : i∈S) : (i-a)*v (insert a S) i = -((a+i)*v S i) := by
    dsimp [v]
    linear_combination -(Real.exp (-(i*t)))*residue_insert_old S a i ha hi
  rw [Finset.sum_congr rfl h,Finset.sum_neg_distrib]; ring
theorem actual_insert_step (S : Finset ℝ) (a : ℝ) (ha : a∉S) (hp : 0<a)
    (hS : ∀ i∈S,0 < i) (t : ℝ) : poleStep a (setWave S) t = setWave (insert a S) t := by
  apply poleStep_of_ode a _ _ _ _ (setWave_deriv S) (setWave_deriv (insert a S)) _ (insert_wave_ode S a ha) t
  rw [setWave_zero S hS,setWave_zero (insert a S) (by simpa using (And.intro hp hS)),
    Finset.card_insert_of_notMem ha,pow_succ]; ring
#print axioms actual_insert_step
end
end Flandrin
