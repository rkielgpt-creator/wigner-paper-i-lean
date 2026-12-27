module
public import LaguerreBinomial

@[expose] public section
namespace Flandrin
open Set MeasureTheory Finset
noncomputable section
def lagCoeff (n j:ℕ) : ℝ := (-1:ℝ)^j * n.choose j / (j.factorial:ℝ)
theorem laguerre_expanded (n:ℕ) (u:ℝ) : laguerre n u=∑j∈range (n+1),lagCoeff n j*u^j := by
  unfold laguerre lagCoeff
  apply Finset.sum_congr rfl; intro j _
  rw [show -u=(-1)*u by ring,mul_pow]; ring
theorem lag_monomial_int (m:ℕ) : IntegrableOn (fun u:ℝ=>u^m*Real.exp (-u)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  have H:=gamma_moment m 1 zero_lt_one
  simpa using (show (∫u:ℝ in Ioi 0,u^m*Real.exp (-(1*u)))≠0 by rw [H]; positivity)
theorem gamma_at_one (n:ℕ) : (∫ u:ℝ in Ioi 0,u^n*Real.exp (-u))=(n.factorial:ℝ) := by
  simpa using gamma_moment n 1 zero_lt_one
theorem lag_times_monom (m n:ℕ) (u:ℝ) :
    (u^m*Real.exp (-u))*laguerre n u = ∑j∈range (n+1),lagCoeff n j * (u^(m+j)*Real.exp (-u)) := by
  rw [laguerre_expanded,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; rw [pow_add];ring
theorem lag_mono_integrable (m n:ℕ) :
    IntegrableOn (fun u:ℝ=>(u^m*Real.exp (-u))*laguerre n u) (Ioi 0) := by
  simp_rw [lag_times_monom]
  exact integrable_finsetSum _ fun j _=>(lag_monomial_int (m+j)).const_mul _
theorem lag_monomial_sum (n m:ℕ) :
    (∫u:ℝ in Ioi 0,(u^m*Real.exp (-u))*laguerre n u) =
    (m.factorial:ℝ)* ∑j∈range (n+1),(-1:ℝ)^j * n.choose j * ((m+j).choose m) := by
  simp_rw [lag_times_monom]
  rw [integral_finsetSum _ (fun j _=>(lag_monomial_int (m+j)).const_mul _),Finset.mul_sum]
  simp_rw [integral_const_mul,gamma_at_one]
  apply Finset.sum_congr rfl;intro j _
  have hc: ((m+j).choose m:ℝ)*m.factorial*j.factorial=(m+j).factorial := by
    exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm] using Nat.add_choose_mul_factorial_mul_factorial j m : (m+j).choose m*m.factorial*j.factorial=(m+j).factorial)
  unfold lagCoeff
  rw [←hc]; field_simp
theorem lag_monomial_exact (n m:ℕ) :
    (∫u:ℝ in Ioi 0,(u^m*Real.exp (-u))*laguerre n u) =
    m.factorial * ((-1:ℝ)^n*m.choose n) := by rw [lag_monomial_sum,laguerre_binomial_cancel]
theorem lag_basis_pair_integral (n m:ℕ) :
    (∫u:ℝ in Ioi 0,(Real.exp (-u)*laguerre n u)*laguerre m u)=
    ∑ j∈range (m+1),lagCoeff m j*((j.factorial:ℝ)*((-1:ℝ)^n*j.choose n)) := by
  have he (u:ℝ) : (Real.exp (-u)*laguerre n u)*laguerre m u =
      ∑ j∈range (m+1),lagCoeff m j*((u^j*Real.exp (-u))*laguerre n u) := by
    rw [laguerre_expanded m u,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _=>(lag_mono_integrable j n).const_mul _)]
  simp_rw [integral_const_mul,lag_monomial_exact]
theorem laguerre_ortho_norm (n:ℕ) :
    (∫u:ℝ in Ioi 0,(Real.exp (-u)*laguerre n u)*laguerre n u)=1 := by
  rw [lag_basis_pair_integral,Finset.sum_eq_single n]
  · simp [lagCoeff,show (n.factorial:ℝ)≠0 by positivity]; field_simp; rw [sq,←mul_pow];simp
  · intro j hj hne; have h:j<n:=Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne
    simp [Nat.choose_eq_zero_of_lt h]
  · simp
#print axioms lag_monomial_exact
#print axioms laguerre_ortho_norm
end
end Flandrin