module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real
noncomputable section
/-- Selecting a perfect odd square for the physical energy makes the fixed
dimension d≥5 growth algebra exact. There is no search at consecutive n. -/
theorem odd_square_energy (m:ℕ):2*((2*m*(m+1):ℕ):ℝ)+1=(2*(m:ℝ)+1)^2:=by push_cast;ring
theorem choose_commuting_scale {d:ℕ}(hd:5≤d)(c b C L:ℝ)(hc:0<c)(hb:0<b)(hC:0<C):
 ∃m:ℕ,20≤m∧L< -(1+2*b)^d+(b/(C*(2*(2*m*(m+1):ℕ)+1:ℝ)^2))*
 (c*Real.sqrt (2*(2*m*(m+1):ℕ)+1:ℝ))^d:=by
 let H:=b*c^d/C
 have hH:0<H:=div_pos (mul_pos hb (pow_pos hc _)) hC
 obtain ⟨m,hm⟩:=exists_nat_gt (max 20 ((L+(1+2*b)^d)/H))
 have hm20:20<(m:ℝ):=(le_max_left _ _).trans_lt hm
 have hmL:(L+(1+2*b)^d)/H<(m:ℝ):=(le_max_right _ _).trans_lt hm
 refine ⟨m,by exact_mod_cast (le_of_lt hm20),?_⟩
 let r:=2*(m:ℝ)+1
 have hr:1≤r:=by dsimp [r];linarith
 have hp:0<r:=by linarith
 have hsq:2*((2*m*(m+1):ℕ):ℝ)+1=r^2:=odd_square_energy m
 change L< -(1+2*b)^d+b/(C*(2*((2*m*(m+1):ℕ):ℝ)+1)^2)*(c*Real.sqrt (2*((2*m*(m+1):ℕ):ℝ)+1))^d
 rw [hsq,Real.sqrt_sq hp.le,mul_pow]
 have he:d=(d-5)+5:=by omega
 have low:1≤r^(d-5):=one_le_pow₀ hr
 have eq:b/(C*(r^2)^2)*(c^d*r^d)=H*r*r^(d-5):=by
  nth_rw 1 [show r^d=r^(d-5)*r^5 by rw [←pow_add,←he]]
  dsimp [H];field_simp <;> ring
 rw [eq]
 have A:= (div_lt_iff₀ hH).mp hmL
 have B:=mul_le_mul_of_nonneg_left low (mul_nonneg hH.le hp.le)
 have U:(m:ℝ)≤r:=by dsimp [r];linarith
 nlinarith [mul_le_mul_of_nonneg_left U hH.le]
#print axioms choose_commuting_scale
end
end Flandrin