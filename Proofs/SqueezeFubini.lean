module
public import DampedSqueeze
public import PlaneIntegrability

@[expose] public section
namespace Flandrin
open MeasureTheory Complex
noncomputable section
theorem damp_squeeze_L1 {s b:ℝ} (hs:0<s) (hb:0<b) (v k l a c:ℝ) (ha:0<a) (hc:0<c) :
 Integrable (fun z:ℝ×ℝ=>dampChirp s b v z.1 z.2*wigner1 (squeezeG k a) (squeezeG l c) z.1 z.2) (volume.prod volume) := by
  simp_rw [damp_squeeze_point _ _ _ _ _ _ _ _ _ ha hc]
  exact (sqChirp_int _ _ _ (by positivity) (by positivity)).const_mul _
theorem damp_squeeze_plane {s b:ℝ} (hs:0<s) (hb:0<b) (v k l a c:ℝ) (ha:0<a) (hc:0<c) :
 (∫z:ℝ×ℝ,dampChirp s b v z.1 z.2*wigner1 (squeezeG k a) (squeezeG l c) z.1 z.2 ∂volume.prod volume) =
 ((squeezeAmp k l a c*positiveFreq (s+2*a*c/(a+c)) (s*b+2/(a+c)) (2*(a-c)/(a+c)-v):ℝ):ℂ) := by
  rw [integral_prod _ (damp_squeeze_L1 hs hb v k l a c ha hc)]
  exact damp_squeeze_integral _ _ _ _ _ _ _ hs hb ha hc
#print axioms damp_squeeze_plane
end
end Flandrin