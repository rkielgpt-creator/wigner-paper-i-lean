module
public import DampedSqueeze
public import ResonanceLower

@[expose] public section
namespace Flandrin
open Real Complex Finset
noncomputable section
def sqCoefficient (s b v k l a c:ℝ) :=
 squeezeAmp k l a c*positiveFreq (s+2*a*c/(a+c)) (s*b+2/(a+c)) (2*(a-c)/(a+c)-v)
def squeezeResponse (s b v:ℝ) (K A:Fin 2→ℝ) :=
 ∑i,∑j,sqCoefficient s b v (K i) (K j) (A i) (A j)
theorem sqCoefficient_pos (s b v k l a c:ℝ) (hs:0<s) (hb:0<b) (hk:0<k) (hl:0<l) (ha:0<a) (hc:0<c) :
 0<sqCoefficient s b v k l a c := by unfold sqCoefficient squeezeAmp positiveFreq;positivity
theorem response_ge (s b v:ℝ) (K A:Fin 2→ℝ) (hs:0<s) (hb:0<b) (hK:∀i,0<K i) (hA:∀i,0<A i) (i j:Fin 2) :
 sqCoefficient s b v (K i) (K j) (A i) (A j)≤squeezeResponse s b v K A := by
  have hpos (k l:Fin 2) := (sqCoefficient_pos s b v (K k) (K l) (A k) (A l) hs hb (hK k) (hK l) (hA k) (hA l)).le
  exact (Finset.single_le_sum (f:=fun l=>sqCoefficient s b v (K i) (K l) (A i) (A l)) (fun l _=>hpos i l) (Finset.mem_univ j)).trans
     (Finset.single_le_sum (f:=fun k=>∑l,sqCoefficient s b v (K k) (K l) (A k) (A l)) (fun k _=>Finset.sum_nonneg (fun l _=>hpos k l)) (Finset.mem_univ i))
def widthK (r:ℝ) : Fin 2→ℝ := ![r,r⁻¹]
def widthA (r:ℝ) : Fin 2→ℝ := ![r^4,r⁻¹^4]
def widthD (r:ℝ) := r^4+r⁻¹^4
def widthGamma (r:ℝ) := 2*(r^4-r⁻¹^4)/widthD r
def peakGain (b:ℝ) := Real.sqrt (8*Real.pi)/(2*Real.sqrt (3*(2+b)+1/4))
theorem width_positive {r:ℝ} (hr:0<r) :
  (∀i,0<widthK r i) ∧ (∀i,0<widthA r i) := by
  constructor <;> intro i <;> fin_cases i <;> simp [widthK,widthA] <;> positivity
theorem widthD_pos {r:ℝ} (hr:0<r) : 0<widthD r := by unfold widthD;positivity
theorem widthGamma_le {r:ℝ} (hr:0<r) : |widthGamma r|≤2 := by
  have h:=widthD_pos hr;have h1:=pow_pos hr 4;have h2:=pow_pos (inv_pos.mpr hr) 4
  unfold widthGamma;rw [abs_le];constructor
  · apply (le_div_iff₀ h).mpr;unfold widthD;linarith
  · apply (div_le_iff₀ h).mpr;unfold widthD;linarith
theorem width_resonance {r b v:ℝ} (hr:0<r) (hb:0<b) (hv:|widthGamma r-v|≤(widthD r)⁻¹) :
  peakGain b*Real.sqrt (widthD r) ≤ squeezeResponse (widthD r)⁻¹ b v (widthK r) (widthA r) := by
  let D:=widthD r
  have hD:=widthD_pos hr
  have hk:=width_positive hr
  have H:=response_ge D⁻¹ b v (widthK r) (widthA r) (inv_pos.mpr hD) hb hk.1 hk.2 0 1
  apply le_trans _ H
  have hc:r^4*r⁻¹^4=1 := by rw [←mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
  have hA:D⁻¹+2*r^4*r⁻¹^4/D=3/D := by rw [mul_assoc, hc];ring
  have hB:D⁻¹*b+2/D=(2+b)/D := by ring
  have he := resonance_lower hD hb hv
  change peakGain b*Real.sqrt D≤(r*r⁻¹/(2*Real.pi)*Real.sqrt (8*Real.pi/D))*(Real.pi/Real.sqrt ((D⁻¹+2*r^4*r⁻¹^4/D)*(D⁻¹*b+2/D)+(widthGamma r-v)^2/4))
  rw [mul_inv_cancel₀ hr.ne',hA,hB]
  unfold peakGain;convert he using 1 <;> ring
#print axioms width_resonance
end
end Flandrin