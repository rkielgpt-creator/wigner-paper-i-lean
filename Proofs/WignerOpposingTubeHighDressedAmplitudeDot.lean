module
public import WignerOpposingTubeHighRadialScalarDot
public import WignerOpposingTubeHighJointGaussianDot
public import WignerOpposingTubeAngularWidthDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-! Dressing the actual high Gaussian by its entire normalized scalar,
the actual tube cutoff, fixed energy/dyadic angular partition and the
smooth Morse-chart Jacobian. Product differentiation keeps the SAME
Gaussian and exactly q^n derivative loss. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def highTubeCoordinate (b:ℝ) (p:HighResidualPoint):ℝ :=
  4*b*p.2.2*p.2.1.2/
    (highRoot b p.2+Real.sqrt (p.2.1.1^2+b*p.2.2^2))

theorem high_tube_coordinate_exact {e R q z t:ℝ} (hq:0<q) (hz:0<z) (ht:0<t) :
    highTubeCoordinate (shearB e)
      ((((1/R)/q),(1/R)*q),((1/q,gamma (shearB e) (q*z) t),z)) =
    t-center (shearB e) (q*z) := by
  let b:=shearB e
  have hb:0<b:=by dsimp [b,shearB]; positivity
  obtain ⟨hr,_,_⟩:=tube_actual_high_scalar_geometry (e:=e) (σ:=1/R) hq hz ht
  have hcenter: center b (q*z)/(2*q)=Real.sqrt ((1/q)^2+b*z^2) := by
    have hrad:0≤1+b*(q*z)^2:=by positivity
    have hq2:0≤q^2:=sq_nonneg q
    have he:(1/q)^2+b*z^2=(1+b*(q*z)^2)/q^2 := by field_simp [hq.ne']
    rw [he,Real.sqrt_div hrad,Real.sqrt_sq hq.le,center]
    field_simp [hq.ne'] <;> ring
  have hdet : (t-center b (q*z))*(t+center b (q*z)) =
      8*b*(q*z)*gamma b (q*z) t :=
    angular_detuning_exact hb (show 0<q*z by positivity)
  unfold highTubeCoordinate
  change 4*b*z*gamma b (q*z) t/
    (highRoot b (((1/q),gamma b (q*z) t),z)+Real.sqrt ((1/q)^2+b*z^2))=_
  rw [←hr,←hcenter]
  have hden:0<t/(2*q)+center b (q*z)/(2*q):=by unfold center; positivity
  change 4*b*z*gamma b (q*z) t/(t/(2*q)+center b (q*z)/(2*q)) =
    t-center b (q*z)
  apply (div_eq_iff hden.ne').mpr
  have h2q : (2:ℝ)*q ≠ 0 := mul_ne_zero (by norm_num) hq.ne'
  calc
    _ = (8*b*(q*z)*gamma b (q*z) t)/(2*q) := by
      apply (eq_div_iff h2q).mpr
      ring
    _ = ((t-center b (q*z))*(t+center b (q*z)))/(2*q) := by rw [hdet]
    _ = _ := by ring

theorem highTubeCoordinate_smooth {b:ℝ} (hb:0<b) :
    ContDiffOn ℝ ∞ (highTubeCoordinate b) (highResidualDomain b) := by
  have hroot:ContDiffOn ℝ ∞ (fun p:HighResidualPoint=>highRoot b p.2) (highResidualDomain b) :=
    (highRoot_smooth b).comp (by fun_prop) (fun p hp=>hp)
  have hS:ContDiffOn ℝ ∞ (fun p:HighResidualPoint=>Real.sqrt (p.2.1.1^2+b*p.2.2^2)) (highResidualDomain b) := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sqrt (by fun_prop)
    have hz:0<p.2.2:=(show p.2∈normalizedDomain b from hp).1
    positivity
  unfold highTubeCoordinate
  apply ContDiffOn.div (by fun_prop) (hroot.add hS)
  intro p hp
  have hrad:0<highRad b p.2:=(show p.2∈normalizedDomain b from hp).2.2.2.1
  have hh:0<highRoot b p.2:=by unfold highRoot; exact Real.sqrt_pos.2 hrad
  positivity

/-- All unscaled smooth factors of the physical high harmonic kernel.
The cutoff is evaluated at the physical t−T0, not γ. The final M is
the fixed compact normalized dyadic/energy angular mask, and includes
the actual smooth inverse-Morse Jacobian when the chart is changed. -/
def highDressedScalar (e:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (P:E→HighResidualPoint) (Z:E→TubeMixData) (M:E→ℂ) (x:E) : ℂ :=
  tubeHighScalarNormalized e j (P x) * tubeMixedReciprocal (Z x) *
    χ (highTubeCoordinate (shearB e) (P x)) * M x

theorem highDressedScalar_smooth (e:ℝ) (j:ℕ)
    {U:Set E} {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {P:E→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPS:MapsTo P U (tubeHighScalarDomain e))
    (hPR:MapsTo P U (highResidualDomain (shearB e)))
    {Z:E→TubeMixData} (hZ:ContDiffOn ℝ ∞ Z U) (hZD:MapsTo Z U tubeMixedDomain)
    {M:E→ℂ} (hM:ContDiffOn ℝ ∞ M U) :
    ContDiffOn ℝ ∞ (highDressedScalar e j χ P Z M) U := by
  have hb:0<shearB e:=by unfold shearB; positivity
  have h1:ContDiffOn ℝ ∞ (fun x=>tubeHighScalarNormalized e j (P x)) U :=
    (tubeHighScalarNormalized_smooth e j).comp hP hPS
  have h2:ContDiffOn ℝ ∞ (fun x=>tubeMixedReciprocal (Z x)) U :=
    tubeMixedReciprocal_smooth.comp hZ hZD
  have h3:ContDiffOn ℝ ∞ (fun x=>χ (highTubeCoordinate (shearB e) (P x))) U :=
    hχ.comp_contDiffOn ((highTubeCoordinate_smooth hb).comp hP hPR)
  exact ((h1.mul h2).mul h3).mul hM

theorem high_joint_exp_smooth {b:ℝ} (hb:0<b) (q:ℝ) {U:Set E}
    {P:E→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPU:MapsTo P U (highResidualDomain b)) {X Y:E→Fin 4→ℝ}
    (hX:∀i,ContDiffOn ℝ ∞ (fun x=>X x i) U)
    (hY:∀i,ContDiffOn ℝ ∞ (fun x=>Y x i) U) :
    ContDiffOn ℝ ∞ (fun y=>Complex.exp (highResidualExponent b q (X y) (Y y) (P y))) U := by
  let I:=Fin 6×Fin 4
  let a:I→E→ℝ := fun i y=>highResidualSix b i.1 (P y)
  let f:I→E→ℝ := fun i y=>highJointLeftScale q i*highJointLeft i X Y y
  let g:I→E→ℝ := fun i y=>highJointRightScale q i*highJointRight i X Y y
  have hsA (i:I):ContDiffOn ℝ ∞ (a i) U :=
    (highResidualSix_smooth hb i.1).comp hP hPU
  have hsF (i:I):ContDiffOn ℝ ∞ (f i) U := by
    apply contDiffOn_const.mul
    rcases i with ⟨i,j⟩
    fin_cases i <;>
      first | exact (hX j).add (hY j) | exact (hX j).sub (hY j) | exact hX j | exact hY j
  have hsG (i:I):ContDiffOn ℝ ∞ (g i) U := by
    apply contDiffOn_const.mul
    rcases i with ⟨i,j⟩
    fin_cases i <;>
      first | exact (hX j).add (hY j) | exact (hX j).sub (hY j) | exact hX j | exact hY j
  have hs:ContDiffOn ℝ ∞ (mixedQuadraticExponent a f g highJointWeight) U :=
    coeffExponent_smooth (fun i=>(hsA i).mul ((hsF i).mul (hsG i))) _
  have he (x:E):mixedQuadraticExponent a f g highJointWeight x =
      highResidualExponent b q (X x) (Y x) (P x):=
    high_joint_exponent_exact b q P X Y x
  simpa only [he] using hs.cexp

def highDressedAmplitude (e:ℝ) (j:ℕ) (q:ℝ) (χ:ℝ→ℂ)
    (P:E→HighResidualPoint) (Z:E→TubeMixData) (M:E→ℂ) (X Y:E→Fin 4→ℝ) (x:E) : ℂ :=
  highDressedScalar e j χ P Z M x *
    Complex.exp (highResidualExponent (shearB e) q (X x) (Y x) (P x))

/-- Actual arbitrary-order mixed coordinate jets of the FULL high angular
amplitude, including all normalized scalar factors. Uniform constants
are fixed by the compact chart, not by the angular frequency, dyadic
q, or the Morse critical point. -/
theorem high_dressed_amplitude_jets (e:ℝ) (j:ℕ)
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {P:E→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPS:MapsTo P U (tubeHighScalarDomain e))
    (hPR:MapsTo P U (highResidualDomain (shearB e)))
    {Z:E→TubeMixData} (hZ:ContDiffOn ℝ ∞ Z U) (hZD:MapsTo Z U tubeMixedDomain)
    {M:E→ℂ} (hM:ContDiffOn ℝ ∞ M U) {X Y:E→Fin 4→ℝ}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun x=>X x i) U)
    (hY:∀ i,ContDiffOn ℝ ∞ (fun x=>Y x i) U) (n:ℕ) :
    ∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ {R q z t:ℝ} {x:E},
      x∈K → 1≤R → 1≤q → 0<z → z≤2 →
      |t-center (shearB e) (q*z)|≤1/(16*shearB e) →
      P x=(((1/R)/q,(1/R)*q),((1/q,gamma (shearB e) (q*z) t),z)) →
      ‖iteratedFDeriv ℝ n (highDressedAmplitude e j q χ P Z M X Y) x‖ ≤
        C*q^n*Real.exp (-c*highEnergy q (X x) (Y x)) := by
  let b:=shearB e
  have hb:1≤b:=by dsimp [b,shearB]; nlinarith [sq_nonneg e]
  let c:=1/(4+2*(7*b)^2+8*b*3^2)
  have hc:0<c:=by dsimp [c]; positivity
  let S:=highDressedScalar e j χ P Z M
  have hs:ContDiffOn ℝ ∞ S U:=highDressedScalar_smooth e j hχ hP hPS hPR hZ hZD hM
  choose A hA hAb using fun k:ℕ=>tube_compact_scalar_jets hU hK hKU hs k
  choose D hD hDb using fun k:ℕ=>high_joint_gaussian_jets
    (zero_lt_one.trans_le hb) hK hU hKU hP hPR hX hY k hc
  let C:=1+∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*D (n-i)
  have hC:0<C:=by
    dsimp [C]
    have hs0:0≤∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*D (n-i):=
      Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (by positivity) (hA i).le) (hD (n-i)).le)
    linarith
  refine ⟨C,c/2,hC,by positivity,?_⟩
  intro R q z t x hx hR hq hz hz' ht hp
  let G:=fun y=>Complex.exp (highResidualExponent b q (X y) (Y y) (P y))
  have hg:ContDiffOn ℝ ∞ G U:=high_joint_exp_smooth (zero_lt_one.trans_le hb) q hP hPR hX hY
  have hdec:(highResidualExponent b q (X x) (Y x) (P x)).re≤
      -c*highEnergy q (X x) (Y x):=by
    rw [hp]
    exact high_joint_physical_decay hb hR hq hz hz' ht (X x) (Y x)
  have hI(k:ℕ):iteratedFDerivWithin ℝ k S U x=iteratedFDeriv ℝ k S x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hs.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))) (hKU hx)
  have hJ(k:ℕ):iteratedFDerivWithin ℝ k G U x=iteratedFDeriv ℝ k G x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hg.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))) (hKU hx)
  have hIJ:iteratedFDerivWithin ℝ n (fun y=>S y*G y) U x=
      iteratedFDeriv ℝ n (fun y=>S y*G y) x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      (((hs.mul hg).of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))) (hKU hx)
  have hL:=norm_iteratedFDerivWithin_mul_le hs hg hU.uniqueDiffOn (hKU hx)
    (show (n:ℕ∞ω)≤∞ by simp)
  simp_rw [hIJ,hI,hJ] at hL
  let W:=Real.exp (-(c/2)*highEnergy q (X x) (Y x))
  have hW:0≤W:=by positivity
  have hq0:0≤q:=by linarith
  change ‖iteratedFDeriv ℝ n (fun y=>S y*G y) x‖≤C*q^n*W
  calc
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*‖iteratedFDeriv ℝ i S x‖*
      ‖iteratedFDeriv ℝ (n-i) G x‖ := hL
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*(D (n-i)*q^(n-i)*W) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hAb i x hx) (by positivity))
        (hDb (n-i) hq hx hdec) (norm_nonneg _) (mul_nonneg (by positivity) (hA i).le)
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*D (n-i)*q^n*W := by
      apply Finset.sum_le_sum
      intro i hi
      have hp:q^(n-i)≤q^n:=pow_le_pow_right₀ hq (Nat.sub_le _ _)
      calc
        _ = ((n.choose i:ℝ)*A i*D (n-i))*q^(n-i)*W:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp
            (mul_nonneg (mul_nonneg (by positivity) (hA i).le) (hD (n-i)).le)) hW
    _ ≤ C*q^n*W := by
      simp only [←Finset.sum_mul]
      dsimp [C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hW

theorem high_energy_polar_exact (q r s θ:ℝ):
    highEnergy q (polarX r) (polarY s θ)=highPolarEnergy q r s θ:=by
  unfold highEnergy highScaledP highPolarEnergy
  rw [squareNorm_scale]

#print axioms high_tube_coordinate_exact
#print axioms highTubeCoordinate_smooth
#print axioms high_joint_exp_smooth
#print axioms high_dressed_amplitude_jets
#print axioms high_energy_polar_exact
end Wigner.Opposing.Tube
