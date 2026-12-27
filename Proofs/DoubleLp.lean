module
public import SqueezeNorm
public import PacketSpace

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Real Finset
open scoped ComplexInnerProductSpace
noncomputable section
def doubleG (r x:ℝ) := squeezeG r (r^4) x+squeezeG r⁻¹ (r⁻¹^4) x
theorem doubleG_memLp (r:ℝ) (hr:0<r) : MemLp (doubleG r) 2 volume := by
  have h (k a:ℝ) (ha:0<a) : MemLp (squeezeG k a) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (by unfold squeezeG;fun_prop)).mpr
    exact (squeezeG_sq_norm_int k a ha).1
  exact (h _ _ (pow_pos hr 4)).add (h _ _ (pow_pos (inv_pos.mpr hr) 4))
def tensorG (d:ℕ) (r:ℝ) := packetTensor (fun _:Fin d=>doubleG r)
theorem tensorG_memLp (d:ℕ) (r:ℝ) (hr:0<r) : MemLp (tensorG d r) 2 volume := by
  have hC : Continuous (tensorG d r) := by unfold tensorG packetTensor doubleG squeezeG;fun_prop
  apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
  have h:=doubleG_memLp r hr
  have hi:Integrable (fun x=>‖doubleG r x‖^2) := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have ht : Integrable (fun x:Fin d→ℝ=>∏ i,‖doubleG r (x i)‖^2) volume := Integrable.fintype_prod (μ:=fun _:Fin d=>(volume:Measure ℝ)) (f:=fun (_:Fin d) (x:ℝ)=>‖doubleG r x‖^2) (fun _=>hi)
  simpa only [tensorG,packetTensor,norm_prod,Finset.prod_pow] using ht
def doubleLp (d:ℕ) (r:ℝ) (hr:0<r) : PhysicalH d := (tensorG_memLp d r hr).toLp _
set_option maxHeartbeats 900000 in
theorem doubleLp_sq (d:ℕ) (r:ℝ) (hr:0<r) : ‖doubleLp d r hr‖^2≤(4*Real.sqrt Real.pi)^d := by
  let f:=doubleLp d r hr
  have he:(f:(Fin d→ℝ)→ℂ)=ᵐ[volume]tensorG d r := (tensorG_memLp d r hr).coeFn_toLp
  have H : (⟪f,f⟫:ℂ)=((∫x:Fin d→ℝ,‖tensorG d r x‖^2:ℝ):ℂ) := by
    rw [MeasureTheory.L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae;filter_upwards [he] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K];push_cast;rfl
  have hnorm : ‖f‖^2=∫x:Fin d→ℝ,‖tensorG d r x‖^2 := by
    have z:=congrArg Complex.re H
    change RCLike.re (inner ℂ f f) = _ at z
    rw [inner_self_eq_norm_sq] at z
    exact z
  rw [show doubleLp d r hr=f by rfl,hnorm]
  simp only [tensorG,packetTensor,norm_prod,←Finset.prod_pow]
  change (∫x:Fin d→ℝ,∏i,‖doubleG r (x i)‖^2 ∂Measure.pi (fun _:Fin d=>(volume:Measure ℝ)))≤_
  rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(volume:Measure ℝ)) (fun (_:Fin d) (x:ℝ)=>‖doubleG r x‖^2)]
  simp only [Finset.prod_const,Finset.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _=>sq_nonneg _) (squeeze_sum_norm r hr) d
#print axioms doubleLp_sq
end
end Flandrin