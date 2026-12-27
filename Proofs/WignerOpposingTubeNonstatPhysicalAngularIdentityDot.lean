module
public import WignerOpposingTubeNonstatActualPacketDot
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
@[expose] public section

/-! Exact physical small-rest and large Fourier angular integral.
The smooth root extension agrees with the original physical roots
where the actual amplitude is nonzero. The two normalized phases
are algebraically the same original μ A cosθ−nθ. Restore the
outside (q²/μ)^2 exactly; no lost circle normalization or factor. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Interval Topology

def tubeNonstatPhysicalAngularPoint (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (x:TubeNonstatFreeCoord) (θ:ℝ):ℂ :=
  let A:=i.g*Real.sqrt x.2.2*Real.sqrt x.1
  let mask:=if large then (1:ℝ) else tubeAngularMaskRestDot A ((i.n:ℝ)/tubeNonstatMu i) θ
  tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g (x,θ)*
    (mask:ℂ)*Complex.exp (Complex.I*((tubeNonstatMu i*A*Real.cos θ-(i.n:ℝ)*θ:ℝ):ℂ))

theorem tubeNonstatPhysicalAngularPoint_exact
    (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {a b c d ηmax gmin G νmax rmax:ℝ} (hε:0<ε)
    (hεa:2*ε≤a) (hεc:2*ε≤c)
    (hE:tsupport E⊆Icc c d×ˢ Icc a b)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (x:TubeNonstatFreeCoord) (θ:ℝ):
    tubeNonstatPhysicalAngularPoint high large e L Q j χ ζ FreqMid D E i x θ=
      tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i (x,θ)*
        tubeAngularExp (tubeNonstatActualOscScale i) (tubeNonstatActualPhase large ε i (x,θ)):=by
  let B:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
  let A:=i.g*Real.sqrt x.2.2*Real.sqrt x.1
  have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  by_cases hz:B (x,θ)=0
  · unfold B at hz
    simp only [tubeNonstatPhysicalAngularPoint,tubeNonstatActualAmplitude,hz,zero_mul,ite_self]
  · have hS:=tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g
        (subset_tsupport _ hz)
    have hEx:=hE hS.2
    have hA:tubeNonstatA ε i.g x=A:=tubeNonstatA_exact hε x
      (hεc.trans hEx.1.1) (hεa.trans hEx.2.1)
    cases large
    · have hPhase:tubeNonstatMu i*tubeNonstatPhase false ε i.g ((i.n:ℝ)/tubeNonstatMu i) (x,θ)=
        tubeNonstatMu i*A*Real.cos θ-(i.n:ℝ)*θ:=by
        unfold tubeNonstatPhase
        simp only [Bool.false_eq_true,ite_false,hA]
        field_simp [hμ.ne'] <;> ring
      have hExp:tubeAngularExp (tubeNonstatMu i)
          (tubeNonstatPhase false ε i.g ((i.n:ℝ)/tubeNonstatMu i) (x,θ))=
        Complex.exp (Complex.I*((tubeNonstatMu i*A*Real.cos θ-(i.n:ℝ)*θ:ℝ):ℂ)):=by
        unfold tubeAngularExp
        rw [←hPhase]
        push_cast
        rw [mul_assoc]
      simp only [tubeNonstatPhysicalAngularPoint,tubeNonstatActualAmplitude,tubeNonstatActualOscScale,
        tubeNonstatActualPhase,tubeNonstatActualRatio,Bool.false_eq_true,ite_false,tubeNonstatRestMask]
      rw [hA,hExp]
    · have hn:0<(i.n:ℝ):=hμ.trans_le (i.hlarge rfl).1
      have hPhase:(i.n:ℝ)*tubeNonstatPhase true ε i.g (tubeNonstatMu i/(i.n:ℝ)) (x,θ)=
          tubeNonstatMu i*A*Real.cos θ-(i.n:ℝ)*θ:=by
        unfold tubeNonstatPhase
        simp only [ite_true,hA]
        field_simp [hn.ne'] <;> ring
      have hExp:tubeAngularExp (i.n:ℝ)
          (tubeNonstatPhase true ε i.g (tubeNonstatMu i/(i.n:ℝ)) (x,θ))=
        Complex.exp (Complex.I*((tubeNonstatMu i*A*Real.cos θ-(i.n:ℝ)*θ:ℝ):ℂ)):=by
        unfold tubeAngularExp
        rw [←hPhase]
        push_cast
        rw [mul_assoc]
      simp only [tubeNonstatPhysicalAngularPoint,tubeNonstatActualAmplitude,tubeNonstatActualOscScale,
        tubeNonstatActualPhase,tubeNonstatActualRatio,ite_true,Complex.ofReal_one,mul_one]
      rw [hExp]

theorem tubeNonstatPhysicalAngular_integral_exact
    (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {a b c d ηmax gmin G νmax rmax:ℝ} (hε:0<ε)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hE:tsupport E⊆Icc c d×ˢ Icc a b)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (x:TubeNonstatFreeCoord):
    (∫ θ in 0..2*Real.pi,tubeNonstatPhysicalAngularPoint high large e L Q j χ ζ FreqMid D E i x θ)=
      (i.q^2/tubeNonstatMu i)^2 •
        tubeNonstatActualNormalized high large e L Q ε j χ ζ FreqMid D E i x:=by
  have hEq: (∫ θ in 0..2*Real.pi,tubeNonstatPhysicalAngularPoint high large e L Q j χ ζ FreqMid D E i x θ)=
      tubePeriodicAngularIntegral (tubeNonstatActualPhase large ε i)
        (tubeNonstatActualAmplitude high large e L Q ε j χ ζ FreqMid D E i)
        (tubeNonstatActualOscScale i) x:=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact tubeNonstatPhysicalAngularPoint_exact high large e L Q ε j χ ζ FreqMid D E
      hε hεa hεc hE i x θ
  rw [hEq]
  unfold tubeNonstatActualNormalized tubeNormalizedNonstationaryAngular
  rw [smul_smul]
  have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  have hq:0< i.q:=zero_lt_one.trans_le i.hq
  rw [show (i.q^2/tubeNonstatMu i)^2*(tubeNonstatMu i/i.q^2)^2=(1:ℝ) by
    field_simp [hq.ne',hμ.ne'],one_smul]

/-- The small-rest integral from the shifted exact periodic
partition is the same circle integral used by the native IBP. -/
theorem tubeNonstatSmallRest_shift_exact
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax)
    (x:TubeNonstatFreeCoord):
    (∫ θ in (-(Real.pi/2))..3*Real.pi/2,
      tubeNonstatPhysicalAngularPoint high false e L Q j χ ζ FreqMid D E i x θ)=
      ∫ θ in 0..2*Real.pi,tubeNonstatPhysicalAngularPoint high false e L Q j χ ζ FreqMid D E i x θ:=by
  let A:=i.g*Real.sqrt x.2.2*Real.sqrt x.1
  let μ:=tubeNonstatMu i
  have hμ:0<μ:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  have hBase:=tubeNonstatBase_periodic high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g x
  have hRest:Function.Periodic (tubeAngularMaskRestDot A ((i.n:ℝ)/μ)) (2*Real.pi):=
    (tube_angular_partition_periodic_dot A ((i.n:ℝ)/μ)).2.2
  have hWave:=tube_angular_phase_exp_periodic_dot A μ hμ.ne' i.n
  have hF:Function.Periodic (tubeNonstatPhysicalAngularPoint high false e L Q j χ ζ FreqMid D E i x) (2*Real.pi):=by
    have hW : (fun θ:ℝ=>Complex.exp (Complex.I*((μ*A*Real.cos θ-(i.n:ℝ)*θ:ℝ):ℂ)))=
        fun θ=>Complex.exp (((μ*tubeAngularPhase A ((i.n:ℝ)/μ) θ:ℝ):ℂ)*Complex.I):=by
      funext θ
      congr 1
      have he:μ*tubeAngularPhase A ((i.n:ℝ)/μ) θ=μ*A*Real.cos θ-(i.n:ℝ)*θ:=by
        unfold tubeAngularPhase
        field_simp [hμ.ne']
      rw [he,mul_comm]
    have hWper:Function.Periodic
        (fun θ:ℝ=>Complex.exp (Complex.I*((μ*A*Real.cos θ-(i.n:ℝ)*θ:ℝ):ℂ))) (2*Real.pi):=by
      rw [hW]
      exact hWave
    intro θ
    have hb:=hBase θ
    change tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g (x,θ+2*Real.pi)=_ at hb
    unfold tubeNonstatPhysicalAngularPoint
    simp only [Bool.false_eq_true,ite_false]
    change tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g (x,θ+2*Real.pi)*
      (tubeAngularMaskRestDot A ((i.n:ℝ)/μ) (θ+2*Real.pi):ℂ)*_=
      tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g (x,θ)*
      (tubeAngularMaskRestDot A ((i.n:ℝ)/μ) θ:ℂ)*_
    rw [hb,hRest θ]
    exact congrArg (fun z:ℂ=>tubeNonstatBase high e L Q j χ ζ FreqMid D E
      (1/i.R) i.q i.η i.g (x,θ)*(tubeAngularMaskRestDot A ((i.n:ℝ)/μ) θ:ℂ)*z) (hWper θ)
  have hSh:=hF.intervalIntegral_add_eq 0 (-(Real.pi/2))
  rw [zero_add,show -(Real.pi/2)+2*Real.pi=3*Real.pi/2 by ring] at hSh
  exact hSh.symm

#print axioms tubeNonstatPhysicalAngularPoint_exact
#print axioms tubeNonstatPhysicalAngular_integral_exact
#print axioms tubeNonstatSmallRest_shift_exact
end Wigner.Opposing.Tube
