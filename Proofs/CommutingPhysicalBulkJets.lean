module
public import CommutingSoninUpper

@[expose] public section
namespace Flandrin
open Real Set
noncomputable section
theorem physical_wLag_bulk_jets (n:ℕ)(t:ℝ)(hE:40≤2*(n:ℝ)+1)
 (hl:(2*(n:ℝ)+1)/20≤t)(hr:t≤19*(2*(n:ℝ)+1)/20):
 |sqrt (2*(n:ℝ)+1)*wLag n t|≤30∧|sqrt (2*(n:ℝ)+1)*dwLag n t|≤30∧
 |sqrt (2*(n:ℝ)+1)*ddwLag n t|≤630:=by
 let E:=2*(n:ℝ)+1
 change 40≤E at hE;change E/20≤t at hl;change t≤19*E/20 at hr
 have hp:0<E:=by linarith
 have ht:1≤t:=by linarith
 have hEt:1≤E-t:=by linarith
 have J:=bulk_sonin_upper n t ht hEt
 change t*soninLag n t≤2*E at J
 have hJ:0≤soninLag n t:=add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by change 0≤E-t;linarith) (sq_nonneg _))
 have hu:soninLag n t≤40:=by
  by_contra! q
  nlinarith [mul_pos (sub_pos.mpr q) hp,mul_nonneg (show 0≤t-E/20 by linarith) hJ]
 have sw:E*(wLag n t)^2≤800:=by
  change t*(dwLag n t)^2+(E-t)*(wLag n t)^2≤40 at hu
  nlinarith [mul_nonneg (show 0≤E-t-E/20 by linarith) (sq_nonneg (wLag n t)),mul_nonneg (show 0≤t by linarith) (sq_nonneg (dwLag n t))]
 have sd:E*(dwLag n t)^2≤800:=by
  change t*(dwLag n t)^2+(E-t)*(wLag n t)^2≤40 at hu
  nlinarith [mul_nonneg (show 0≤t-E/20 by linarith) (sq_nonneg (dwLag n t)),mul_nonneg (show 0≤E-t by linarith) (sq_nonneg (wLag n t))]
 have hb(x:ℝ)(hx:E*x^2≤800):|sqrt E*x|≤30:=by
  have H:(sqrt E*x)^2≤800:=by rwa [mul_pow,Real.sq_sqrt hp.le]
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num:0≤(30:ℝ))).mp
  rw [sq_abs];linarith
 have hw:=hb _ sw
 have hd:=hb _ sd
 change |sqrt E*wLag n t|≤30∧|sqrt E*dwLag n t|≤30∧|sqrt E*ddwLag n t|≤630
 refine ⟨hw,hd,?_⟩
 have eq:t*(sqrt E*ddwLag n t)= -(sqrt E*dwLag n t)-(E-t)*(sqrt E*wLag n t):=by
  change _= -_-(2*(n:ℝ)+1-t)*_;linear_combination Real.sqrt E*physicalLag_ode n t
 have a:=abs_sub (-(sqrt E*dwLag n t)) ((E-t)*(sqrt E*wLag n t))
 rw [←eq,abs_mul t,abs_of_nonneg (show 0≤t by linarith),abs_neg,abs_mul (E-t),abs_of_nonneg (show 0≤E-t by linarith)] at a
 have H:=mul_le_mul_of_nonneg_left hw (show 0≤E-t by linarith)
 by_contra! q
 nlinarith [mul_pos (sub_pos.mpr q) (show 0<t by linarith)]
#print axioms physical_wLag_bulk_jets
end
end Flandrin