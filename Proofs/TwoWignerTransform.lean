module
public import SqueezeSum
public import SqueezeFubini
public import ResponsePeak

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset
noncomputable section
def twoW (K A:Fin 2→ℝ) (z:ℝ×ℝ) : ℂ :=
 wigner1 (fun u=>∑i,squeezeG (K i) (A i) u) (fun u=>∑i,squeezeG (K i) (A i) u) z.1 z.2
theorem twoW_int (K A:Fin 2→ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
 Integrable (twoW K A) (volume.prod volume) := by
  unfold twoW;simp_rw [squeeze_sum_wigner K A _ _ hK hA]
  exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>squeeze_wigner_int (K i) (K j) (A i) (A j) (hA i) (hA j)
theorem twoW_transform {s b:ℝ} (hs:0<s) (hb:0<b) (v:ℝ) (K A:Fin 2→ℝ) (hK:∀i,0<K i) (hA:∀i,0<A i) :
 (∫z:ℝ×ℝ,dampChirp s b v z.1 z.2*twoW K A z ∂volume.prod volume)=(squeezeResponse s b v K A:ℂ) := by
  let F (i j:Fin 2) (z:ℝ×ℝ) := dampChirp s b v z.1 z.2*wigner1 (squeezeG (K i) (A i)) (squeezeG (K j) (A j)) z.1 z.2
  have hi (i j:Fin 2):Integrable (F i j) (volume.prod volume) := damp_squeeze_L1 hs hb _ _ _ _ _ (hA i) (hA j)
  have h (z:ℝ×ℝ):dampChirp s b v z.1 z.2*twoW K A z=∑i,∑j,F i j z := by
    unfold twoW F;rw [squeeze_sum_wigner K A _ _ hK hA];simp only [Finset.mul_sum]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))]
  unfold squeezeResponse;push_cast
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finsetSum _ (fun j _=>hi i j)]
  apply Finset.sum_congr rfl;intro j _
  exact damp_squeeze_plane hs hb v _ _ _ _ (hA i) (hA j)
#print axioms twoW_transform
end
end Flandrin