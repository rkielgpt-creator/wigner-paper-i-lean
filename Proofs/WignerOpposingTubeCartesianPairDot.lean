module
public import WignerOpposingTubeEnergyAngularPairDot
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Literal Cartesian double-shell pairing, through exact Euclidean
polar energy variables and the normalized angular Hilbert space.
The transformation is made on genuinely integrable continuous compact
shells before any bound. This is independent of stationary-phase or
the parameter kernel, so it may be used under the retained signed
finite temporal band integral without losing oscillation. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Function Metric
open scoped InnerProductSpace ComplexInnerProductSpace BigOperators ComplexConjugate

section CompactFubini
variable {A B C D:Type*}
  [MetricSpace A] [CompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MetricSpace C] [CompactSpace C] [SecondCountableTopology C]
  [MeasurableSpace C] [BorelSpace C]
  [MetricSpace D] [CompactSpace D] [SecondCountableTopology D]
  [MeasurableSpace D] [BorelSpace D]

theorem tube_compact_integral_continuous (μ:Measure B) [IsFiniteMeasure μ]
    (F:A→B→ℂ) (hF:Continuous (uncurry F)):
    Continuous (fun a=>∫ b,F a b ∂μ) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ:=μ) hF
      (s:=Set.univ) isCompact_univ)

theorem tube_compact_integral_swap (μ:Measure A) [IsFiniteMeasure μ]
    (ν:Measure B) [IsFiniteMeasure ν] (F:A→B→ℂ)
    (hF:Continuous (uncurry F)):
    (∫ a,∫ b,F a b ∂ν ∂μ)=(∫ b,∫ a,F a b ∂μ ∂ν):=by
  exact integral_integral_swap
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Exact rearrangement of the four compact variables. Integrability
at every permutation follows from compactness and continuity, not
from the equality of totalized integrals. -/
theorem tube_compact_four_integral_swap
    (μA:Measure A) [IsFiniteMeasure μA] (μB:Measure B) [IsFiniteMeasure μB]
    (μC:Measure C) [IsFiniteMeasure μC] (μD:Measure D) [IsFiniteMeasure μD]
    (F:A→B→C→D→ℂ)
    (hF:Continuous (fun p:(A×B)×(C×D)=>F p.1.1 p.1.2 p.2.1 p.2.2)):
    (∫ a,∫ b,∫ c,∫ d,F a b c d ∂μD ∂μC ∂μB ∂μA)=
      (∫ b,∫ d,∫ a,∫ c,F a b c d ∂μC ∂μA ∂μD ∂μB):=by
  have hswap(a:A)(b:B):
      (∫ c,∫ d,F a b c d ∂μD ∂μC)=
        ∫ d,∫ c,F a b c d ∂μC ∂μD:=by
    apply tube_compact_integral_swap
    exact hF.comp (by fun_prop : Continuous (fun p:C×D=>((a,b),p)))
  let G:(A×B)×D→ℂ:=fun p=>∫ c,F p.1.1 p.1.2 c p.2 ∂μC
  have hG:Continuous G:=by
    apply tube_compact_integral_continuous (μ:=μC)
    exact hF.comp (by fun_prop : Continuous (fun p:((A×B)×D)×C=>(p.1.1,(p.2,p.1.2))))
  let H:A×B→ℂ:=fun p=>∫ d,G (p,d) ∂μD
  have hH:Continuous H:=tube_compact_integral_continuous μD _ hG
  calc
    _ = ∫ a,∫ b,H (a,b) ∂μB ∂μA:=by simp only [H,G,hswap]
    _ = ∫ b,∫ a,H (a,b) ∂μA ∂μB:=tube_compact_integral_swap μA μB _ hH
    _ = _ :=by
      apply integral_congr_ae
      filter_upwards with b
      apply tube_compact_integral_swap
      exact hG.comp (by fun_prop : Continuous (fun p:A×D=>((p.1,b),p.2)))
end CompactFubini

def tubeEnergyPoint {a b:ℝ} (u:TubeEnergyInterval a b) (ω:TubeSphere):TubeE4 :=
  Real.sqrt (u:ℝ) • (ω:TubeE4)

theorem tubeEnergyPoint_norm_sq {a b:ℝ} (ha:0<a)
    (u:TubeEnergyInterval a b) (ω:TubeSphere):
    ‖tubeEnergyPoint u ω‖^2=(u:ℝ):=by
  have hω:‖(ω:TubeE4)‖=1:=mem_sphere_zero_iff_norm.mp ω.property
  unfold tubeEnergyPoint
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hω,mul_one,
    Real.sq_sqrt (ha.le.trans u.property.1)]

theorem tubeEnergyPoint_joint_continuous (a b:ℝ):
    Continuous (fun p:TubeEnergyInterval a b×TubeSphere=>tubeEnergyPoint p.1 p.2):=by
  unfold tubeEnergyPoint
  fun_prop

/-- Two actual transformations of restricted Euclidean measure, with
both π²u factors retained and the four compact integrals reordered
without replacing any of their complex values by absolute values. -/
theorem tube_cartesian_double_shell_integral {a b c d:ℝ}
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (k:TubeE4→TubeE4→ℂ) (hk:Continuous (uncurry k)):
    (∫ y in tubeEnergyShell c d,∫ x in tubeEnergyShell a b,k y x)=
      (∫ u:TubeEnergyInterval c d,∫ v:TubeEnergyInterval a b,
        ∫ ω:TubeSphere,∫ ψ:TubeSphere,
          ((Real.pi^2*(u:ℝ)):ℝ) • (((Real.pi^2*(v:ℝ)):ℝ) •
            k (tubeEnergyPoint u ω) (tubeEnergyPoint v ψ))
          ∂tubeSphereProb ∂tubeSphereProb ∂tubeEnergyMeasure a b ∂tubeEnergyMeasure c d):=by
  have hx(y:TubeE4):IntegrableOn (k y) (tubeEnergyShell a b):=
    (hk.comp (by fun_prop : Continuous (fun x:TubeE4=>(y,x)))).continuousOn.integrableOn_compact
      (tubeEnergyShell_compact hb)
  have hy:Continuous (fun y=>∫ x in tubeEnergyShell a b,k y x):=
    continuous_parametric_integral_of_continuous hk (tubeEnergyShell_compact hb)
  have hyi:IntegrableOn (fun y=>∫ x in tubeEnergyShell a b,k y x) (tubeEnergyShell c d):=
    hy.continuousOn.integrableOn_compact (tubeEnergyShell_compact hd)
  have he(y:TubeE4): (∫ x in tubeEnergyShell a b,k y x)=
      ∫ ψ:TubeSphere,∫ v:TubeEnergyInterval a b,
        (Real.pi^2*(v:ℝ)) • k y (tubeEnergyPoint v ψ) ∂tubeEnergyMeasure a b ∂tubeSphereProb:=by
    exact tube_shell_energy_integral ha _ (hx y)
  rw [tube_shell_energy_integral hc _ hyi]
  simp_rw [he,←integral_smul]
  let F:TubeSphere→TubeEnergyInterval c d→TubeSphere→TubeEnergyInterval a b→ℂ:=
    fun ω u ψ v=>(Real.pi^2*(u:ℝ)) • ((Real.pi^2*(v:ℝ)) •
      k (tubeEnergyPoint u ω) (tubeEnergyPoint v ψ))
  have hF:Continuous (fun p:(TubeSphere×TubeEnergyInterval c d)×
      (TubeSphere×TubeEnergyInterval a b)=>F p.1.1 p.1.2 p.2.1 p.2.2):=by
    unfold F tubeEnergyPoint
    fun_prop
  exact tube_compact_four_integral_swap tubeSphereProb (tubeEnergyMeasure c d)
    tubeSphereProb (tubeEnergyMeasure a b) F hF

/-- Exact isotropic Gaussian kernel pairing under the physical radial
energy transform. A and C are genuinely complex, not their moduli.
The additional radial scalar is π²√u√v, because the two wave factors
are π√u and π√v. Inserting the already proved angular eigenvalue then
produces 2π² I_n(C√uv)/C as in (6.6). -/
theorem tube_cartesian_gaussian_shell_pair {a b c d:ℝ}
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (f g:TubeE4→ℂ) (hf:Continuous f) (hg:Continuous g)
    (A C:C(ℝ×ℝ,ℂ)):
    (∫ y in tubeEnergyShell c d,∫ x in tubeEnergyShell a b,
      A (‖x‖^2,‖y‖^2)*f x*Complex.exp (C (‖x‖^2,‖y‖^2)*(⟪x,y⟫_ℝ:ℂ))*
        conj (g y)) =
      (∫ u:TubeEnergyInterval c d,∫ v:TubeEnergyInterval a b,
        ((Real.pi^2*Real.sqrt (u:ℝ)*Real.sqrt (v:ℝ):ℝ):ℂ)*A ((v:ℝ),(u:ℝ))*
          inner ℂ (tubeEnergyAngularWave g hg u)
            (angularExponentialOperator (C ((v:ℝ),(u:ℝ))*
              (Real.sqrt (u:ℝ):ℂ)*(Real.sqrt (v:ℝ):ℂ)) (tubeEnergyAngularWave f hf v))
        ∂tubeEnergyMeasure a b ∂tubeEnergyMeasure c d):=by
  let k:TubeE4→TubeE4→ℂ:=fun y x=>
    A (‖x‖^2,‖y‖^2)*f x*Complex.exp (C (‖x‖^2,‖y‖^2)*(⟪x,y⟫_ℝ:ℂ))*
      conj (g y)
  have hk:Continuous (uncurry k):=by
    unfold k uncurry
    fun_prop
  change (∫ y in tubeEnergyShell c d,∫ x in tubeEnergyShell a b,k y x)=_
  rw [tube_cartesian_double_shell_integral ha hc hb hd k hk]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  rw [energy_angular_exponential_pair f g hf hg]
  simp_rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with ψ
  have hx:=tubeEnergyPoint_norm_sq ha v ψ
  have hy:=tubeEnergyPoint_norm_sq hc u ω
  have hdot:(⟪tubeEnergyPoint v ψ,tubeEnergyPoint u ω⟫_ℝ:ℂ)=
      (Real.sqrt (u:ℝ):ℂ)*(Real.sqrt (v:ℝ):ℂ)*angularDotKernel (ω,ψ):=by
    unfold tubeEnergyPoint angularDotKernel
    simp only [ContinuousMap.coe_mk,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (ψ:TubeE4) (ω:TubeE4)]
    push_cast
    ring
  have hu:Real.sqrt (u:ℝ)^2=(u:ℝ):=Real.sq_sqrt (hc.le.trans u.property.1)
  have hv:Real.sqrt (v:ℝ)^2=(v:ℝ):=Real.sq_sqrt (ha.le.trans v.property.1)
  unfold k
  rw [hx,hy,hdot]
  simp only [tubeEnergyPoint,Complex.real_smul,map_mul,Complex.conj_ofReal]
  push_cast
  rw [show C ((v:ℝ),(u:ℝ))*((Real.sqrt (u:ℝ):ℂ)*(Real.sqrt (v:ℝ):ℂ)*
      angularDotKernel (ω,ψ))=C ((v:ℝ),(u:ℝ))*(Real.sqrt (u:ℝ):ℂ)*
      (Real.sqrt (v:ℝ):ℂ)*angularDotKernel (ω,ψ) by ring]
  have hscaleR:Real.pi^2*(u:ℝ)*(Real.pi^2*(v:ℝ))=
      (Real.pi^2*Real.sqrt (u:ℝ)*Real.sqrt (v:ℝ))*
        (Real.pi*Real.sqrt (v:ℝ))*(Real.pi*Real.sqrt (u:ℝ)):=by
    calc
      _ = Real.pi^2*(Real.sqrt (u:ℝ))^2*
          (Real.pi^2*(Real.sqrt (v:ℝ))^2):=by rw [hu,hv]
      _ = _ :=by ring
  have hscale:((Real.pi^2*(u:ℝ):ℝ):ℂ)*((Real.pi^2*(v:ℝ):ℝ):ℂ)=
      ((Real.pi^2*Real.sqrt (u:ℝ)*Real.sqrt (v:ℝ):ℝ):ℂ)*
        ((Real.pi*Real.sqrt (v:ℝ):ℝ):ℂ)*((Real.pi*Real.sqrt (u:ℝ):ℝ):ℂ):=by
    exact_mod_cast hscaleR
  push_cast at hscale
  linear_combination (norm:=ring)
    (A ((v:ℝ),(u:ℝ))*f (Real.sqrt (v:ℝ) • (ψ:TubeE4))*
      Complex.exp (C ((v:ℝ),(u:ℝ))*(Real.sqrt (u:ℝ):ℂ)*
        (Real.sqrt (v:ℝ):ℂ)*angularDotKernel (ω,ψ))*
      conj (g (Real.sqrt (u:ℝ) • (ω:TubeE4))))*hscale

#print axioms tube_compact_integral_continuous
#print axioms tube_compact_integral_swap
#print axioms tube_compact_four_integral_swap
#print axioms tubeEnergyPoint_norm_sq
#print axioms tubeEnergyPoint_joint_continuous
#print axioms tube_cartesian_double_shell_integral
#print axioms tube_cartesian_gaussian_shell_pair
end Wigner.Opposing.Tube
