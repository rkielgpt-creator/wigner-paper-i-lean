module
public import WignerOpposingSeparatedPhysicalBandBoundDot

@[expose] public section

/-! Exact scalar z-slope specialization of the actual intermediate
and high bands. Globally continuous/smooth extensions are used only
for the Fourier proof; on an open neighborhood of the physical
z interval their values and derivatives are unchanged. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real Complex Filter
open scoped ContDiff Topology

theorem separatedRealCoeff_extension_dot {O K : Set ℝ} {a : ℝ→ℝ}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O) (ha : ContDiffOn ℝ ∞ a O) :
    ∃ A : ℝ→ℝ,ContDiff ℝ ∞ A ∧
      ∀ z∈K,A =ᶠ[𝓝 z] a := by
  obtain ⟨F,hF,U,hU,hKU,hUO,hEq⟩ := separated_smooth_extension_dot hO hK hKO
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ha)
  let A (z : ℝ) := (F z).re
  refine ⟨A,Complex.reCLM.contDiff.comp hF,?_⟩
  intro z hz
  filter_upwards [hU.mem_nhds (hKU hz)] with x hx
  simp [A,hEq x hx]

theorem separatedIntermediate_coeff_smoothOn_dot {b γ : ℝ} (hb : b≠0) :
    let O := {z : ℝ | (γ,z)∈separatedIntermediateDomainDot b}
    IsOpen O ∧ ContDiffOn ℝ ∞ (separatedIntermediateADot b γ) O ∧
      ContDiffOn ℝ ∞ (separatedIntermediateCDot b γ) O := by
  let O := {z : ℝ | (γ,z)∈separatedIntermediateDomainDot b}
  have hLine : Continuous (fun z : ℝ => (γ,z)) := continuous_const.prodMk continuous_id
  have hO : IsOpen O := (separatedIntermediateDomain_open_dot b).preimage hLine
  have hRad : ContDiff ℝ ∞ (fun z : ℝ => 1+b*z^2+2*b*z*γ) := by fun_prop
  have hT : ContDiffOn ℝ ∞ (fun z => angularT b z γ) O := by
    unfold angularT
    have hRadOn : ContDiffOn ℝ ∞ (fun z : ℝ => 1+b*z^2+2*b*z*γ) O :=
      hRad.contDiffOn
    exact (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => (2:ℝ)) O).mul
      (hRadOn.sqrt (fun z hz => (show 0 < 1+b*z^2+2*b*z*γ from hz.2).ne'))
  have hDen : ContDiff ℝ ∞ (fun z : ℝ => 4*b*z) := by fun_prop
  have hDen0 (z : ℝ) (hz : z∈O) : 4*b*z≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hb) hz.1.ne'
  exact ⟨hO,((hT.sub contDiffOn_const).div hDen.contDiffOn hDen0).sub contDiffOn_const,
    ((hT.add contDiffOn_const).neg.div hDen.contDiffOn hDen0).sub contDiffOn_const⟩

/-- The exact source-level scalar z chart discharges the globally
extended slope interface in the intermediate band. -/
theorem separatedIntermediate_slopes_interface_dot {b l u G : ℝ}
    (hb : 1≤b) (hl : 0<l) (hlu : l≤u) :
    ∃ m δ : ℝ, 0<m ∧ 0<δ ∧ ∀ η,
      (∀ g∈Icc (-G) G,|η*g|≤δ) →
      (∀ g∈Icc (-G) G,∀ z∈Icc l u,0<1+b*z^2+2*b*z*(η*g)) →
      SeparatedBandSlopesDot false b 1 η l u G m := by
  obtain ⟨m,δ,hm,hδ,hS⟩ := separatedIntermediate_uniform_z_slopes_dot hb hl hlu
  refine ⟨m,δ,hm,hδ,?_⟩
  intro η hγ hRad g hg
  let O := {z : ℝ | (η*g,z)∈separatedIntermediateDomainDot b}
  have hKO : Icc l u⊆O := fun z hz => ⟨hl.trans_le hz.1,hRad g hg z hz⟩
  obtain ⟨hO,hA,hC⟩ := separatedIntermediate_coeff_smoothOn_dot
    (b:=b) (γ:=η*g) (zero_lt_one.trans_le hb).ne'
  obtain ⟨A,hA',hEA⟩ := separatedRealCoeff_extension_dot hO isCompact_Icc hKO hA
  obtain ⟨C,hC',hEC⟩ := separatedRealCoeff_extension_dot hO isCompact_Icc hKO hC
  refine ⟨A,C,separatedIntermediateDzADot b (η*g),separatedIntermediateDzCDot b (η*g),
    hA'.continuous,hC'.continuous,?_,?_⟩
  · intro z hz
    exact ⟨(hEA z hz).eq_of_nhds,(hEC z hz).eq_of_nhds⟩
  · intro z hz
    obtain ⟨h1,h2,hda,hdc⟩ := hS (η*g) z (hγ g hg) hz
    exact ⟨hda.congr_of_eventuallyEq (hEA z hz),hdc.congr_of_eventuallyEq (hEC z hz),h1,h2⟩

/-- Reuse the exact author high-band coefficient derivatives and
uniform positive lower bounds, including the limiting r=0 chart. -/
theorem separatedHigh_slopes_interface_dot {b G : ℝ} (hb : 1≤b) :
    ∃ m δ : ℝ,0<m ∧ 0<δ ∧ ∀ q η,
      (∀ g∈Icc (-G) G,(1/q,η*g)∈Metric.closedBall (0:ℝ×ℝ) δ) →
      (∀ g∈Icc (-G) G,∀ z∈Icc (1/2:ℝ) 2, (((1/q,η*g),z):BandPoint)∈normalizedDomain b) ∧
      SeparatedBandSlopesDot true b q η (1/2) 2 G m := by
  obtain ⟨δ,m,hδ,hm,hS,_⟩ := bandCoeff_uniform_jets hb
  refine ⟨m,δ,hm,hδ,?_⟩
  intro q η hγ
  have hD (g : ℝ) (hg : g∈Icc (-G) G) (z : ℝ) (hz : z∈Icc (1/2:ℝ) 2) :=
    hS (((1/q,η*g),z):BandPoint) ⟨hγ g hg,hz⟩
  refine ⟨fun g hg z hz => (hD g hg z hz).1,?_⟩
  intro g hg
  let P (z : ℝ) : BandPoint := ((1/q,η*g),z)
  let O := P ⁻¹' normalizedDomain b
  have hP : ContDiff ℝ ∞ P := by unfold P; fun_prop
  have hO : IsOpen O := (normalizedDomain_open b).preimage hP.continuous
  have hKO : Icc (1/2:ℝ) 2⊆O := fun z hz => (hD g hg z hz).1
  have hb0 := zero_lt_one.trans_le hb
  have hA : ContDiffOn ℝ ∞ (fun z=> highA b (P z)) O :=
    (highA_smooth hb0).comp hP.contDiffOn (fun _ h => h)
  have hC : ContDiffOn ℝ ∞ (fun z=> highC b (P z)) O :=
    (highC_smooth hb0).comp hP.contDiffOn (fun _ h => h)
  obtain ⟨A,hA',hEA⟩ := separatedRealCoeff_extension_dot hO isCompact_Icc hKO hA
  obtain ⟨C,hC',hEC⟩ := separatedRealCoeff_extension_dot hO isCompact_Icc hKO hC
  refine ⟨A,C,fun z=>bandDz (highA b) (P z),fun z=>bandDz (highC b) (P z),
    hA'.continuous,hC'.continuous,?_,?_⟩
  · intro z hz
    exact ⟨(hEA z hz).eq_of_nhds,(hEC z hz).eq_of_nhds⟩
  · intro z hz
    have ha := bandDz_actual hb0 .highFirst (hD g hg z hz).1
    have hc := bandDz_actual hb0 .highSecond (hD g hg z hz).1
    exact ⟨ha.congr_of_eventuallyEq (hEA z hz),hc.congr_of_eventuallyEq (hEC z hz),
      ((hD g hg z hz).2 .highFirst).le,((hD g hg z hz).2 .highSecond).le⟩

#print axioms separatedRealCoeff_extension_dot
#print axioms separatedIntermediate_coeff_smoothOn_dot
#print axioms separatedIntermediate_slopes_interface_dot
#print axioms separatedHigh_slopes_interface_dot

end Wigner.Opposing.Tube
