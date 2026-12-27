module
public import WignerOpposingTubeMixedQuadraticJetDot
public import WignerOpposingTubeHighGaussianDot
public import WignerOpposingTubeAngularWidthDot

@[expose] public section

/-! Actual normalized high residual in arbitrary smooth compact spatial
charts: coefficients are the exact six residual coefficients, scaled
factors are literally q(X+Y), X−Y, X, Y. This proves joint parameter,
radial and angular derivative bounds with loss exactly q^n. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def highJointLeft (i:Fin 6×Fin 4) (X Y:E→Fin 4→ℝ) (x:E) : ℝ :=
  match i.1.val with
  | 0 => highP (X x) (Y x) i.2
  | 1 => highD (X x) (Y x) i.2
  | 2 => highP (X x) (Y x) i.2
  | 3 => X x i.2
  | 4 => Y x i.2
  | _ => X x i.2

def highJointRight (i:Fin 6×Fin 4) (X Y:E→Fin 4→ℝ) (x:E) : ℝ :=
  match i.1.val with
  | 0 => highP (X x) (Y x) i.2
  | 1 => highD (X x) (Y x) i.2
  | 2 => highD (X x) (Y x) i.2
  | 3 => X x i.2
  | _ => Y x i.2

def highJointLeftScale (q:ℝ) (i:Fin 6×Fin 4) : ℝ :=
    if i.1=0 ∨ i.1=2 then q else 1

def highJointRightScale (q:ℝ) (i:Fin 6×Fin 4) : ℝ :=
    if i.1=0 then q else 1

def highJointWeight (i:Fin 6×Fin 4) : ℂ :=
    if i.1≤2 then 1 else if i.1=5 then Complex.I else -Complex.I

/-- Actual coordinatewise representation of the six-term exponent. -/
theorem high_joint_exponent_exact (b q:ℝ) (P:E→HighResidualPoint)
    (X Y:E→Fin 4→ℝ) (x:E) :
    mixedQuadraticExponent
      (fun (i:Fin 6×Fin 4) y=>highResidualSix b i.1 (P y))
      (fun i y=>highJointLeftScale q i*highJointLeft i X Y y)
      (fun i y=>highJointRightScale q i*highJointRight i X Y y)
      highJointWeight x =
    highResidualExponent b q (X x) (Y x) (P x) := by
  unfold mixedQuadraticExponent highResidualExponent coeffExponent
  simp only [Fintype.sum_prod_type,Fin.sum_univ_six]
  norm_num [highJointLeft,highJointRight,highJointLeftScale,highJointRightScale,
    highJointWeight,highWeights,highScaledP,squareNorm,scalarProd,Fin.sum_univ_four,
    Complex.real_smul,smul_eq_mul]
  ring

theorem high_joint_coordinate_squares {q:ℝ} (hq:1≤q)
    (X Y:E→Fin 4→ℝ) (x:E) (i:Fin 6×Fin 4) :
    |highJointLeftScale q i*highJointLeft i X Y x|^2 ≤ highEnergy q (X x) (Y x) ∧
    |highJointRightScale q i*highJointRight i X Y x|^2 ≤ highEnergy q (X x) (Y x) := by
  let XX:=X x
  let YY:=Y x
  let Q:=highEnergy q XX YY
  have hcoord (v:Fin 4→ℝ) (j:Fin 4) : (v j)^2≤squareNorm v := by
    unfold squareNorm
    exact Finset.single_le_sum (fun k (_:k∈Finset.univ)=>sq_nonneg (v k)) (Finset.mem_univ j)
  have hP (j:Fin 4) : (q*highP XX YY j)^2≤Q :=
    (hcoord (highScaledP q XX YY) j).trans
      (le_add_of_nonneg_right (squareNorm_nonneg _))
  have hD (j:Fin 4) : (highD XX YY j)^2≤Q :=
    (hcoord (highD XX YY) j).trans
      (le_add_of_nonneg_left (squareNorm_nonneg _))
  have hXY:2*(squareNorm XX+squareNorm YY)≤Q := highEnergy_dominates hq XX YY
  have hX j : (XX j)^2≤Q := (hcoord XX j).trans
    (by nlinarith only [squareNorm_nonneg XX,squareNorm_nonneg YY,hXY])
  have hY j : (YY j)^2≤Q := (hcoord YY j).trans
    (by nlinarith only [squareNorm_nonneg XX,squareNorm_nonneg YY,hXY])
  simp only [sq_abs]
  rcases i with ⟨i,j⟩
  constructor <;> fin_cases i <;>
    simp [highJointLeft,highJointRight,highJointLeftScale,highJointRightScale] <;>
    first | exact hP j | exact hD j | exact hX j | exact hY j

theorem high_scaled_coordinate_jets {U:Set E} (hU:IsOpen U) {x:E} (hx:x∈U)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) {A p s Q:ℝ}
    (hA:1≤A) (hp:1≤p) (hs0:0≤s) (hs1:s≤p) (hQ:0≤Q)
    (h0:|s*f x|^2≤Q) (n:ℕ)
    (hj:∀ k≤n,‖iteratedFDeriv ℝ k f x‖≤A) :
    ∀ k≤n,‖iteratedFDeriv ℝ k (fun y=>s*f y) x‖≤A*Real.sqrt (1+Q)*p^k := by
  have hS:1≤Real.sqrt (1+Q) := by
    exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith)
  intro k hk
  rcases k with _|k
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
    have hle:|s*f x|≤Real.sqrt (1+Q) :=
      Real.le_sqrt_of_sq_le (h0.trans (by linarith))
    exact hle.trans (le_mul_of_one_le_left (by positivity) hA)
  · have he:=iteratedFDeriv_const_smul_apply'
      (a:=s) (((hf.of_le (by simp)).contDiffAt (hU.mem_nhds hx)):
        ContDiffAt ℝ (k+1:ℕ) f x)
    change iteratedFDeriv ℝ (k+1:ℕ) (fun y=>s*f y) x =
      s • iteratedFDeriv ℝ (k+1:ℕ) f x at he
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
    have hP:p≤p^(k+1) := by
      calc
        p=p^1 := (pow_one p).symm
        _≤p^(k+1) := pow_le_pow_right₀ hp (by omega)
    calc
      s*‖iteratedFDeriv ℝ (k+1:ℕ) f x‖≤p*A :=
        mul_le_mul hs1 (hj _ hk) (norm_nonneg _) (zero_le_one.trans hp)
      _≤A*Real.sqrt (1+Q)*p^(k+1) := by
        calc
          p*A=A*p := by ring
          _≤A*p^(k+1) := mul_le_mul_of_nonneg_left hP (by positivity)
          _≤_ := by
            have hh:=le_mul_of_one_le_right (show 0≤A by positivity) hS
            exact mul_le_mul_of_nonneg_right hh (by positivity)

/-- Uniform all-order derivative estimate of the actual high residual
on a fixed compact smooth chart. The hypotheses concern only smooth
coordinate charts and the actual normalized real part, proved
separately below from the manuscript's true Gaussian. -/
theorem high_joint_gaussian_jets {b:ℝ} (hb:0<b)
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    {P:E→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPU:MapsTo P U (highResidualDomain b))
    {X Y:E→Fin 4→ℝ}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun x=>X x j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun x=>Y x j) U)
    (n:ℕ) {c:ℝ} (hc:0<c) :
    ∃ C:ℝ,0<C ∧ ∀ {q:ℝ} (hq:1≤q) {x:E} (hx:x∈K),
      (highResidualExponent b q (X x) (Y x) (P x)).re≤ -c*highEnergy q (X x) (Y x) →
      ‖iteratedFDeriv ℝ n (fun y=>Complex.exp (highResidualExponent b q (X y) (Y y) (P y))) x‖
        ≤ C*q^n*Real.exp (-(c/2)*highEnergy q (X x) (Y x)) := by
  let I:=Fin 6×Fin 4
  let a:I→E→ℝ := fun i y=>highResidualSix b i.1 (P y)
  let u:I→E→ℝ := fun i=>highJointLeft i X Y
  let v:I→E→ℝ := fun i=>highJointRight i X Y
  have hsA (i:I):ContDiffOn ℝ ∞ (a i) U :=
    (highResidualSix_smooth hb i.1).comp hP hPU
  have hsU (i:I):ContDiffOn ℝ ∞ (u i) U := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> simp only [u,highJointLeft,highP,highD] <;>
      first | exact (hX j).add (hY j) | exact (hX j).sub (hY j) | exact hX j | exact hY j
  have hsV (i:I):ContDiffOn ℝ ∞ (v i) U := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> simp only [v,highJointRight,highP,highD] <;>
      first | exact (hX j).add (hY j) | exact (hX j).sub (hY j) | exact hX j | exact hY j
  obtain ⟨A,hA,ha⟩:=compact_finite_chart_jets hK hU hKU hsA n
  obtain ⟨B,hB,hu⟩:=compact_finite_chart_jets hK hU hKU hsU n
  obtain ⟨D,hD,hv⟩:=compact_finite_chart_jets hK hU hKU hsV n
  let L:=A+B+D
  have hL:1≤L := by dsimp [L]; linarith
  have hL0:0<L := zero_lt_one.trans_le hL
  let M:=1+(Fintype.card I:ℝ)*L^3*3^n
  let C:=((n.factorial:ℝ)^2*M^n*(2/c)^n*Real.exp (c/2))
  have hC:0<C := by dsimp [C,M]; positivity
  refine ⟨C,hC,?_⟩
  intro q hq x hx hdecay
  let Q:=highEnergy q (X x) (Y x)
  let f:I→E→ℝ := fun i y=>highJointLeftScale q i*u i y
  let g:I→E→ℝ := fun i y=>highJointRightScale q i*v i y
  have hq0:0≤q := zero_le_one.trans hq
  have hQ:0≤Q:=highEnergy_nonneg _ _ _
  have hsF (i:I):ContDiffOn ℝ ∞ (f i) U := contDiffOn_const.mul (hsU i)
  have hsG (i:I):ContDiffOn ℝ ∞ (g i) U := contDiffOn_const.mul (hsV i)
  have hscaleU (i:I):0≤highJointLeftScale q i ∧ highJointLeftScale q i≤q := by
    unfold highJointLeftScale
    split <;> constructor <;> first | exact hq0 | exact le_rfl | exact zero_le_one | exact hq
  have hscaleV (i:I):0≤highJointRightScale q i ∧ highJointRightScale q i≤q := by
    unfold highJointRightScale
    split <;> constructor <;> first | exact hq0 | exact le_rfl | exact zero_le_one | exact hq
  have hW (i:I):‖highJointWeight i‖≤1 := by
    unfold highJointWeight
    split
    · simp
    · split <;> simp
  have hf (i:I) (k:ℕ) (hk:k≤n):
      ‖iteratedFDeriv ℝ k (f i) x‖≤L*Real.sqrt (1+Q)*q^k :=
    high_scaled_coordinate_jets hU (hKU hx) (hsU i) hL hq
      (hscaleU i).1 (hscaleU i).2 hQ (high_joint_coordinate_squares hq X Y x i).1 n
      (fun j hj=>(hu i j hj x hx).trans (by dsimp [L]; linarith)) k hk
  have hg (i:I) (k:ℕ) (hk:k≤n):
      ‖iteratedFDeriv ℝ k (g i) x‖≤L*Real.sqrt (1+Q)*q^k :=
    high_scaled_coordinate_jets hU (hKU hx) (hsV i) hL hq
      (hscaleV i).1 (hscaleV i).2 hQ (high_joint_coordinate_squares hq X Y x i).2 n
      (fun j hj=>(hv i j hj x hx).trans (by dsimp [L]; linarith)) k hk
  have hA' (i:I) (k:ℕ) (hk:k≤n):‖iteratedFDeriv ℝ k (a i) x‖≤L*q^k := by
    exact (ha i k hk x hx).trans ((show A≤L by dsimp [L]; linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)))
  have he (y:E):mixedQuadraticExponent a f g highJointWeight y =
      highResidualExponent b q (X y) (Y y) (P y) :=
    high_joint_exponent_exact b q P X Y y
  have hM := mixed_quadratic_gaussian_jets hU (hKU hx) hsA hsF hsG n
      hL hq hQ hc hW hA' hf hg (by rw [he]; exact hdecay)
  simp only [he] at hM
  simpa only [C,M,Q,mul_comm (q^n)] using hM

/-- The physical real part input for the joint theorem, on every actual
high-frequency tube point; no assumed decay is used in this endpoint. -/
theorem high_joint_physical_decay {b R q z t:ℝ} (hb:1≤b) (hR:1≤R)
    (hq:1≤q) (hz:0<z) (hz':z≤2) (ht:|t-center b (q*z)|≤1/(16*b))
    (X Y:Fin 4→ℝ) :
    (highResidualExponent b q X Y
      ((((1/R)/q),(1/R)*q),((1/q,gamma b (q*z) t),z))).re ≤
        -(1/(4+2*(7*b)^2+8*b*3^2))*highEnergy q X Y := by
  have hb0:=zero_lt_one.trans_le hb
  have hR0:=zero_lt_one.trans_le hR
  have hq0:=zero_lt_one.trans_le hq
  have hτ:0<q*z:=by positivity
  have ht0:0<t:=(tube_square_error hb hτ.le ht).1
  have hE:=high_residual_exponent_exact hb0 hR0 hq0 hz ht0 X Y
  obtain ⟨ha,hB,hC⟩ := undamped_coefficients hb0.ne' hτ.ne' t
  have hzero:(exponent b (frequency 0 (q*z)) t
      (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re=0 := by
    unfold exponent
    rw [ha,hB,hC]
    simp [Complex.mul_re]
  dsimp only at hE
  rw [hE,Complex.sub_re,hzero,sub_zero]
  have hco:=high_actual_normalized_gaussian hb hR hq hz hz' rfl ht X Y
  let L:=4+2*(7*b)^2+8*b*3^2
  have hL:0<L:=by dsimp [L]; positivity
  have hco':highEnergy q X Y≤L*(-(exponent b (frequency (1/R) (q*z)) t
    (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re) := by
    unfold highEnergy highScaledP
    rw [squareNorm_scale]
    exact hco
  have h:highEnergy q X Y/L≤ -(exponent b (frequency (1/R) (q*z)) t
    (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re :=
    (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hco')
  change (exponent b (frequency (1/R) (q*z)) t
    (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re≤
      -(1/L)*highEnergy q X Y
  linarith only [h,show highEnergy q X Y/L=(1/L)*highEnergy q X Y by ring]

/-- Full chart theorem instantiated on the original physical tube, not
an abstract Gaussian bound. The chart variable ranges over a compact
subset of its actual open regular domain. This includes the polar
chart and, by choosing its smooth actual inverse in the coordinate
maps, each parameter-dependent Morse chart. -/
theorem high_joint_actual_physical_gaussian_jets {b:ℝ} (hb:1≤b)
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    {P:E→HighResidualPoint} (hP:ContDiffOn ℝ ∞ P U)
    (hPU:MapsTo P U (highResidualDomain b)) {X Y:E→Fin 4→ℝ}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun x=>X x j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun x=>Y x j) U) (n:ℕ) :
    ∃ C c:ℝ,0<C ∧ 0<c ∧ ∀ {R q z t:ℝ} {x:E},
      x∈K → 1≤R → 1≤q → 0<z → z≤2 →
      |t-center b (q*z)|≤1/(16*b) →
      P x=(((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z)) →
      ‖iteratedFDeriv ℝ n (fun y=>Complex.exp
        (highResidualExponent b q (X y) (Y y) (P y))) x‖≤
          C*q^n*Real.exp (-c*highEnergy q (X x) (Y x)) := by
  let L:=4+2*(7*b)^2+8*b*3^2
  have hL:0<L := by dsimp [L]; positivity
  obtain ⟨C,hC,hjets⟩:=high_joint_gaussian_jets
    (zero_lt_one.trans_le hb) hK hU hKU hP hPU hX hY n
      (c:=1/L) (by positivity)
  refine ⟨C,(1/L)/2,hC,by positivity,?_⟩
  intro R q z t x hx hR hq hz hz' ht hp
  apply hjets hq hx
  rw [hp]
  exact high_joint_physical_decay hb hR hq hz hz' ht (X x) (Y x)

#print axioms high_joint_actual_physical_gaussian_jets
#print axioms high_joint_exponent_exact
#print axioms high_joint_coordinate_squares
#print axioms high_scaled_coordinate_jets
#print axioms high_joint_gaussian_jets
#print axioms high_joint_physical_decay
end Wigner.Opposing.Tube
