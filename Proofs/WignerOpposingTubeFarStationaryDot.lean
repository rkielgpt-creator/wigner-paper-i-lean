module
public import WignerOpposingTubeCoordinatesDot
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


/-! Actual far-detuned Cartesian phase of supplement §6.3.
The stationary set is confined to a nonzero input position shell,
uniformly in q, K, λ, with completely explicit constants. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real
open scoped BigOperators

def farP (q : ℝ) (X Y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => X i+q*Y i

def farB (K k : ℝ) (P Y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (K*k/2)*P i+2*Y i

def farPhase (b a z : ℝ) (P B : Fin 4 → ℝ) : ℝ :=
  z-z*squareNorm P/4+z*squareNorm B/(4*b*(a^2+z^2))

def farDz (b a z : ℝ) (P B : Fin 4 → ℝ) : ℝ :=
  1-squareNorm P/4 -
    (z^2-a^2)/(4*b*(a^2+z^2)^2)*squareNorm B

def farDk (b a z K : ℝ) (P B : Fin 4 → ℝ) : ℝ :=
  z*K*scalarProd P B/(4*b*(a^2+z^2))

theorem farPhase_dz {b a z : ℝ} (hb : 0 < b) (hz : 0 < z)
    (P B : Fin 4 → ℝ) :
    HasDerivAt (fun w : ℝ => farPhase b a w P B) (farDz b a z P B) z := by
  have hnum := (hasDerivAt_id z).mul_const (squareNorm B)
  have hden := ((hasDerivAt_const z (a^2)).add
    ((hasDerivAt_id z).fun_pow 2)).const_mul (4*b)
  have hden0 : 4*b*(a^2+z^2) ≠ 0 := by positivity
  have hlin := (hasDerivAt_id z).sub (((hasDerivAt_id z).mul_const (squareNorm P)).div_const 4)
  have hs0 : a^2+z^2 ≠ 0 := by positivity
  convert hlin.add (hnum.div hden hden0) using 1
  · funext w
    simp [farPhase]
  · simp [farDz]
    field_simp [hb.ne',hs0] <;> ring

theorem farB_sq_dk (K k : ℝ) (P Y : Fin 4 → ℝ) :
    HasDerivAt (fun w : ℝ => squareNorm (farB K w P Y))
      (K*scalarProd P (farB K k P Y)) k := by
  have h (i : Fin 4) :
      HasDerivAt (fun w : ℝ => ((K*w/2)*P i+2*Y i)^2)
        (K*(P i*((K*k/2)*P i+2*Y i))) k := by
    have hlin := ((((hasDerivAt_id k).const_mul K).div_const 2).mul_const (P i)).add
      (hasDerivAt_const k (2*Y i))
    convert hlin.fun_pow 2 using 1 <;> simp <;> ring
  have hs := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  convert hs using 1
  · rfl
  · simp [scalarProd,farB,Finset.mul_sum]

theorem farPhase_dk {b a z : ℝ} (K k : ℝ) (P Y : Fin 4 → ℝ) :
    HasDerivAt (fun w : ℝ => farPhase b a z P (farB K w P Y))
      (farDk b a z K P (farB K k P Y)) k := by
  have h := ((farB_sq_dk K k P Y).const_mul z).div_const (4*b*(a^2+z^2))
  convert (hasDerivAt_const k (z-z*squareNorm P/4)).add h using 1
  · funext w
    simp [farPhase]
  · simp [farDk] <;> ring

theorem far_shell_identity (K k : ℝ) (P Y : Fin 4 → ℝ) :
    4*squareNorm Y =
      squareNorm (farB K k P Y)+(K*k/2)^2*squareNorm P -
        K*k*scalarProd P (farB K k P Y) := by
  unfold squareNorm scalarProd farB
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem far_coeff_bounds {b a z : ℝ} (hb : 1 ≤ b)
    (ha : |a| ≤ 1/4) (hz : 1/2 ≤ z) (hz' : z ≤ 2) :
    1/(1024*b) ≤ (z^2-a^2)/(4*b*(a^2+z^2)^2) ∧
      (z^2-a^2)/(4*b*(a^2+z^2)^2) ≤ 1 ∧
      1/(40*b) ≤ z/(4*b*(a^2+z^2)) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hz0 : 0 < z := by linarith
  have ha2 : a^2 ≤ 1/16 := by
    have h := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at h
    norm_num at h ⊢
    exact h
  have hz2lo : 1/4 ≤ z^2 := by nlinarith only [hz,sq_nonneg (z-1/2)]
  have hz2hi : z^2 ≤ 4 := by
    have h := pow_le_pow_left₀ hz0.le hz' 2
    norm_num at h ⊢
    exact h
  let F := a^2+z^2
  have hF0 : 0 < F := by unfold F; positivity
  have hFhi : F ≤ 5 := by unfold F; linarith
  have hF2hi : F^2 ≤ 25 := by
    have h := pow_le_pow_left₀ hF0.le hFhi 2
    norm_num at h ⊢
    exact h
  have hD0 : 0 < 4*b*F^2 := by positivity
  have hDhi : 4*b*F^2 ≤ 100*b := by
    nlinarith only [mul_le_mul_of_nonneg_left hF2hi (show 0 ≤ 4*b by positivity)]
  have hB0 : 0 < 4*b*F := by positivity
  have hBhi : 4*b*F ≤ 20*b := by
    nlinarith only [mul_le_mul_of_nonneg_left hFhi (show 0 ≤ 4*b by positivity)]
  change 1/(1024*b) ≤ (z^2-a^2)/(4*b*F^2) ∧
      (z^2-a^2)/(4*b*F^2) ≤ 1 ∧ 1/(40*b) ≤ z/(4*b*F)
  refine ⟨?_,?_,?_⟩
  · apply (div_le_div_iff₀ (by positivity : 0 < 1024*b) hD0).mpr
    nlinarith only [hDhi,hb0.le,mul_nonneg hb0.le (show 0 ≤ z^2-a^2-3/16 by linarith)]
  · apply (div_le_iff₀ hD0).mpr
    have hFz : z^2 ≤ F := by unfold F; linarith [sq_nonneg a]
    have hF2 : z^4 ≤ F^2 := by
      have h := pow_le_pow_left₀ (sq_nonneg z) hFz 2
      simpa only [← pow_mul] using h
    have hP : z^2 ≤ 4*z^4 := by
      nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 4*z^2-1 by linarith)]
    have hF2' : 4*z^4 ≤ 4*b*F^2 := by
      have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ F^2 by positivity)
      nlinarith only [hF2,h]
    linarith only [hP,hF2',sq_nonneg a]
  · apply (div_le_div_iff₀ (by positivity : 0 < 40*b) hB0).mpr
    nlinarith only [hBhi,mul_nonneg hb0.le (show 0 ≤ z-1/2 by linarith)]

def shellMin (c0 : ℝ) : ℝ := min 1 (c0^2/16)

def stationaryTolerance (b c0 : ℝ) : ℝ :=
  min (1/(4096*b)) (shellMin c0/(1024*b*(1+4096*b)))

theorem stationaryTolerance_pos {b c0 : ℝ} (hb : 1 ≤ b) (hc0 : 0 < c0) :
    0 < stationaryTolerance b c0 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  unfold stationaryTolerance shellMin
  exact lt_min (by positivity) (div_pos (lt_min zero_lt_one (by positivity)) (by positivity))

/-- The simultaneous small parameter derivatives imply a nonzero input
shell. This is the actual large-relative-detuning geometry of §6.3;
the dyadic z,k supports are [1/2,2] and 1/2≤|k|≤2. -/
theorem stationary_input_shell {b a z K k c0 : ℝ}
    (hb : 1 ≤ b) (ha : |a| ≤ 1/4) (hz : 1/2 ≤ z) (hz' : z ≤ 2)
    (hc0 : 0 < c0) (hK : c0 ≤ K) (hk : 1/2 ≤ |k|) (hk' : |k| ≤ 2)
    (P Y : Fin 4 → ℝ)
    (hsmallZ : |farDz b a z P (farB K k P Y)| ≤
      stationaryTolerance b c0*(1+squareNorm P+squareNorm (farB K k P Y)))
    (hsmallK : |farDk b a z K P (farB K k P Y)| ≤
      stationaryTolerance b c0*(1+squareNorm P+squareNorm (farB K k P Y))) :
    shellMin c0/16 ≤ squareNorm Y ∧ squareNorm Y ≤ 4096*b*(1+K)^2 := by
  let B := farB K k P Y
  let p := squareNorm P
  let v := squareNorm B
  let d := scalarProd P B
  let c := stationaryTolerance b c0
  let m := 1/(1024*b)
  let m0 := shellMin c0
  let S := p+v
  let L := (z^2-a^2)/(4*b*(a^2+z^2)^2)
  let D := z/(4*b*(a^2+z^2))
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hK0 := hc0.trans_le hK
  have hp : 0 ≤ p := squareNorm_nonneg _
  have hv : 0 ≤ v := squareNorm_nonneg _
  have hS : 0 ≤ S := by unfold S; positivity
  have hm : 0 < m := by unfold m; positivity
  have hm4 : m ≤ 1/4 := by
    unfold m
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : 0 < c := stationaryTolerance_pos hb hc0
  have hc4 : c ≤ m/4 := by
    unfold c stationaryTolerance m
    apply (min_le_left _ _).trans_eq
    field_simp [hb0.ne'] <;> ring
  have hc1 : c ≤ 1/4 := by linarith
  have hm0 : 0 < m0 := by unfold m0 shellMin; exact lt_min zero_lt_one (by positivity)
  have hm0' : m0 ≤ 1 := min_le_left _ _
  have hc0lim : c ≤ m0/(1024*b*(1+4096*b)) := min_le_right _ _
  obtain ⟨hmL,hL1,hD⟩ := far_coeff_bounds hb ha hz hz'
  change m ≤ L at hmL
  change L ≤ 1 at hL1
  change 1/(40*b) ≤ D at hD
  have hD0 : 0 < D := (by positivity : 0 < 1/(40*b)).trans_le hD
  have hZ : |1-p/4-L*v| ≤ c*(1+S) := by
    simpa only [farDz,B,p,v,c,S,add_assoc] using hsmallZ
  have hleadlo : m*S ≤ p/4+L*v := by
    unfold S
    nlinarith only [mul_le_mul_of_nonneg_right hm4 hp,
      mul_le_mul_of_nonneg_right hmL hv]
  have hleadhi : p/4+L*v ≤ S := by
    unfold S
    nlinarith only [hp,mul_le_mul_of_nonneg_right hL1 hv]
  have hcS := mul_le_mul_of_nonneg_right hc4 (show 0 ≤ 1+S by positivity)
  have hcS' := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 1+S by positivity)
  have hSlo : 1/2 ≤ S := by
    nlinarith only [(abs_le.mp hZ).2,hleadhi,hcS']
  have hSprod : m*S ≤ 4 := by
    nlinarith only [(abs_le.mp hZ).1,hleadlo,hcS,hm4]
  have hShi : S ≤ 4096*b := by
    unfold m at hSprod
    have h := (div_le_iff₀ (by positivity : 0 < 1024*b)).mp
      (show S/(1024*b) ≤ 4 by simpa [div_eq_mul_inv,mul_comm] using hSprod)
    linarith only [h]
  have hKsmall : D* |K*d| ≤ c*(1+S) := by
    have hEq : farDk b a z K P B = D*(K*d) := by
      unfold farDk D d
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    rw [hEq,abs_mul,abs_of_pos hD0] at hsmallK
    simpa only [c,S,p,v,B,add_assoc] using hsmallK
  have hDsmall : |K*d| ≤ 40*b*c*(1+S) := by
    have h := (mul_le_mul_of_nonneg_right hD (abs_nonneg (K*d))).trans hKsmall
    have hh : |K*d| / (40*b) ≤ c*(1+S) := by
      simpa [div_eq_mul_inv,mul_comm] using h
    have := (div_le_iff₀ (by positivity : 0 < 40*b)).mp hh
    nlinarith only [this]
  have hcs : c*(1+S) ≤ m0/(1024*b) := by
    calc
      c*(1+S) ≤ (m0/(1024*b*(1+4096*b)))*(1+4096*b) :=
        mul_le_mul hc0lim (by linarith only [hShi]) (by positivity) (by positivity)
      _ = _ := by field_simp [hb0.ne',show 1+4096*b ≠ 0 by positivity] <;> ring
  have hcross : |K*k*d| ≤ m0/8 := by
    rw [show K*k*d=k*(K*d) by ring,abs_mul]
    calc
      |k| * |K*d| ≤ 2*(40*b*c*(1+S)) :=
        mul_le_mul hk' hDsmall (abs_nonneg _) (by positivity)
      _ ≤ 80*b*(m0/(1024*b)) := by
        rw [show 2*(40*b*c*(1+S))=80*b*(c*(1+S)) by ring]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ m0/8 := by
        have heq : 80*b*(m0/(1024*b))=(80/1024)*m0 := by
          field_simp [hb0.ne'] <;> ring
        rw [heq]
        linarith
  have hcoeff : m0 ≤ (K*k/2)^2 := by
    have hp' : c0/4 ≤ |K*k/2| := by
      rw [abs_div,abs_mul,abs_of_pos hK0]
      norm_num
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have hh := mul_le_mul hK hk (by norm_num : (0:ℝ)≤1/2) hK0.le
      nlinarith only [hh]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ c0/4) hp' 2
    rw [sq_abs] at hh
    apply (min_le_right 1 (c0^2/16)).trans
    nlinarith only [hh]
  have hidentity : 4*squareNorm Y = v+(K*k/2)^2*p-K*k*d :=
    far_shell_identity K k P Y
  have hlow : m0*S ≤ v+(K*k/2)^2*p := by
    unfold S
    nlinarith only [mul_le_mul_of_nonneg_right hm0' hv,
      mul_le_mul_of_nonneg_right hcoeff hp]
  have hlow' := mul_le_mul_of_nonneg_left hSlo hm0.le
  refine ⟨?_,?_⟩
  · change m0/16 ≤ squareNorm Y
    nlinarith only [hidentity,hlow,hlow',hm0.le,(abs_le.mp hcross).2]
  · have hcoeffhi : (K*k/2)^2 ≤ K^2 := by
      have hkl : |K*k/2| ≤ K := by
        rw [abs_div,abs_mul,abs_of_pos hK0]
        norm_num
        exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hk' hK0.le])
      have hh := pow_le_pow_left₀ (abs_nonneg _) hkl 2
      rwa [sq_abs] at hh
    have hquad : v+(K*k/2)^2*p ≤ (1+K)^2*S := by
      have hp' : (K*k/2)^2 ≤ (1+K)^2 := by
        nlinarith only [hcoeffhi,hK0.le]
      have hv' : 1 ≤ (1+K)^2 := by nlinarith only [hK0.le,sq_nonneg K]
      unfold S
      nlinarith only [mul_le_mul_of_nonneg_right hp' hp,
        mul_le_mul_of_nonneg_right hv' hv]
    have hQ := mul_le_mul_of_nonneg_left hShi (sq_nonneg (1+K))
    have hD' : 1 ≤ 4096*b*(1+K)^2 := by
      have hh := mul_le_mul_of_nonneg_left
        (show (1:ℝ)≤(1+K)^2 by nlinarith only [hK0.le,sq_nonneg K]) hb0.le
      nlinarith only [hh,hb]
    nlinarith only [hidentity,hquad,hQ,(abs_le.mp hcross).1,hm0',hD']

/-- Same conclusion for the actual phase and its two derivatives,
not only formal independent scalar gradient variables. -/
theorem farPhase_stationary_shell {b a z K k q c0 : ℝ}
    (hb : 1 ≤ b) (ha : |a| ≤ 1/4) (hz : 1/2 ≤ z) (hz' : z ≤ 2)
    (hc0 : 0 < c0) (hK : c0 ≤ K) (hk : 1/2 ≤ |k|) (hk' : |k| ≤ 2)
    (X Y : Fin 4 → ℝ)
    (hsmallZ : |deriv (fun w => farPhase b a w (farP q X Y) (farB K k (farP q X Y) Y)) z| ≤
      stationaryTolerance b c0*(1+squareNorm (farP q X Y)+squareNorm (farB K k (farP q X Y) Y)))
    (hsmallK : |deriv (fun w => farPhase b a z (farP q X Y) (farB K w (farP q X Y) Y)) k| ≤
      stationaryTolerance b c0*(1+squareNorm (farP q X Y)+squareNorm (farB K k (farP q X Y) Y))) :
    shellMin c0/16 ≤ squareNorm Y ∧ squareNorm Y ≤ 4096*b*(1+K)^2 := by
  rw [(farPhase_dz (zero_lt_one.trans_le hb) (by linarith : 0 < z) _ _).deriv] at hsmallZ
  rw [(farPhase_dk K k _ _).deriv] at hsmallK
  exact stationary_input_shell hb ha hz hz' hc0 hK hk hk' _ Y hsmallZ hsmallK

#print axioms farPhase_dz
#print axioms farPhase_dk
#print axioms stationary_input_shell
#print axioms farPhase_stationary_shell

end Wigner.Opposing.Tube
