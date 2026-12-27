module
public import SqueezeWigner

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
def wigKernel (f g:ℝ→ℂ) (q p u:ℝ) := Complex.exp (-(I*u*p))*f (q+u/2)*conj (g (q-u/2))
theorem squeeze_kernel_int (k l a c q p:ℝ) (hk:0<k) (hl:0<l) (ha:0<a) (hc:0<c) :
 Integrable (wigKernel (squeezeG k a) (squeezeG l c) q p) := by
  apply Integrable.of_integral_ne_zero
  intro h
  have hw:wigner1 (squeezeG k a) (squeezeG l c) q p=0 := by unfold wigner1;change _*(∫u,wigKernel _ _ q p u)=0;rw [h,mul_zero]
  rw [squeeze_wigner _ _ _ _ _ _ ha hc] at hw
  have hp : ((k*l/(2*Real.pi)*Real.sqrt (8*Real.pi/(a+c)):ℝ):ℂ)≠0 := by exact_mod_cast (show k*l/(2*Real.pi)*Real.sqrt (8*Real.pi/(a+c))≠0 by positivity)
  exact (mul_ne_zero hp (Complex.exp_ne_zero _)) hw
theorem squeeze_sum_wigner (K A:Fin 2→ℝ) (q p:ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
 wigner1 (fun x=>∑i,squeezeG (K i) (A i) x) (fun x=>∑i,squeezeG (K i) (A i) x) q p =
 ∑i,∑j,wigner1 (squeezeG (K i) (A i)) (squeezeG (K j) (A j)) q p := by
  let f (i:Fin 2) := squeezeG (K i) (A i)
  let L (i j:Fin 2) := wigKernel (f i) (f j) q p
  have hi (i j:Fin 2) : Integrable (L i j) := squeeze_kernel_int _ _ _ _ q p (hK i) (hK j) (hA i) (hA j)
  have hu (u:ℝ) : wigKernel (fun x=>f 0 x+f 1 x) (fun x=>f 0 x+f 1 x) q p u =
    (L 0 0 u+L 0 1 u)+(L 1 0 u+L 1 1 u) := by simp only [L,wigKernel,map_add];ring
  change wigner1 (fun x=>∑i,f i x) (fun x=>∑i,f i x) q p=∑i,∑j,wigner1 (f i) (f j) q p
  simp only [Fin.sum_univ_two,wigner1]
  change (1/(2*(Real.pi:ℂ)))*(∫u,wigKernel (fun x=>f 0 x+f 1 x) (fun x=>f 0 x+f 1 x) q p u)=
    (_*(∫u,L 0 0 u)+_*(∫u,L 0 1 u))+(_*(∫u,L 1 0 u)+_*(∫u,L 1 1 u))
  simp_rw [hu]
  rw [integral_add (f:=fun u=>L 0 0 u+L 0 1 u) (g:=fun u=>L 1 0 u+L 1 1 u) ((hi 0 0).add (hi 0 1)) ((hi 1 0).add (hi 1 1)),integral_add (hi 0 0) (hi 0 1),integral_add (hi 1 0) (hi 1 1)]
  ring
#print axioms squeeze_sum_wigner
end
end Flandrin