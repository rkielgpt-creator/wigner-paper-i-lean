module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real
theorem commuting_parameters (B δ:ℝ)(hB:0<B)(hδ:0<δ):
 ∃b C:ℝ,0<b∧b≤1∧0<C∧2*b≤1/12∧9*(2*b)<δ∧
 ∀E:ℝ,1≤E→
 let a:=b/(C*E)
 (a/E)*B≤1/2 ∧ 2*a*B≤b*exp (-1)/(2*E) ∧ b+2*a*B≤2*b:=by
 let b:=min (1/48:ℝ) (δ/36)
 let C:=8*B*exp 1+1
 have hb:0<b:=lt_min (by norm_num) (div_pos hδ (by norm_num))
 have hbu:b≤1/48:=min_le_left _ _
 have hδb:b≤δ/36:=min_le_right _ _
 have hex:1≤exp 1:=one_le_exp_iff.mpr zero_le_one
 have hp:0<C:=by dsimp [C];positivity
 have hC:2*B≤C:=by dsimp [C];nlinarith [mul_le_mul_of_nonneg_left hex hB.le]
 have hc:4*B≤exp (-1)*C:=by
  have ep:=Real.exp_pos (-1)
  have hh:exp (-1)*exp 1=1:=by rw [←Real.exp_add];norm_num
  dsimp only [C];calc 4*B≤8*B+exp (-1):=by linarith
                         _=exp (-1)*(8*B*exp 1+1):=by linear_combination -(8*B)*hh
 refine ⟨b,C,hb,by linarith,hp,by linarith,by linarith,?_⟩
 intro E he
 have he0:0<E:=by linarith
 have hCE:0<C*E:=mul_pos hp he0
 let a:=b/(C*E)
 have he1:2*a*B≤b/E:=by
  apply (le_div_iff₀ he0).mpr
  have heq:2*a*B*E=b*(2*B)/C:=by dsimp [a];field_simp <;>ring
  rw [heq,div_le_iff₀ hp];exact mul_le_mul_of_nonneg_left hC hb.le
 have he2:b/E≤b:=by apply (div_le_iff₀ he0).mpr;simpa using mul_le_mul_of_nonneg_left he hb.le
 have ha:0≤a:=div_nonneg hb.le hCE.le
 have hAB:a/E*B≤a*B:=by rw [div_mul_eq_mul_div,div_le_iff₀ he0];simpa using mul_le_mul_of_nonneg_left he (mul_nonneg ha hB.le)
 refine ⟨by linarith,?_,by linarith⟩
 change 2*a*B≤b*exp (-1)/(2*E)
 apply (le_div_iff₀ (by positivity:0<2*E)).mpr
 have eq:2*a*B*(2*E)=b*(4*B)/C:=by dsimp [a];field_simp <;>ring
 rw [eq,div_le_iff₀ hp,mul_assoc];exact mul_le_mul_of_nonneg_left hc hb.le
#print axioms commuting_parameters
end Flandrin