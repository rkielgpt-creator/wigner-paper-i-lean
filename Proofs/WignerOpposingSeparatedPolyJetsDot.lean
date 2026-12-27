module
public import WignerOpposingSeparatedResidualDot
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Exact algebra of all derivatives of the true high Gaussian
and the eventual angular multiplier. With Q=q² and μ the detuning
scale, every differentiated term is a polynomial monomial times the
same exponential, with smooth coefficient on the bounded chart.
This is the mechanism that proves uniform mixed jets rather than
assuming them. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def separatedDirectionalDot (f : E→ℂ) (e p : E) : ℂ :=
  fderiv ℝ f p e

theorem separatedDirectional_smooth_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f) (e : E) :
    ContDiff ℝ ∞ (separatedDirectionalDot f e) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem separatedDirectional_line_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f)
    (p e : E) (g : ℝ) :
    HasDerivAt (fun x : ℝ => f (p+x•e)) (separatedDirectionalDot f e (p+g•e)) g := by
  have hline : HasDerivAt (fun x : ℝ => p+x•e) e g := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id g).smul_const e).const_add p
  change HasDerivAt (fun x : ℝ => f (p+x•e)) (fderiv ℝ f (p+g•e) e) g
  exact (hf.differentiable (by simp) (p+g•e)).hasFDerivAt.comp_hasDerivAt g hline

abbrev SeparatedPolyTermDot (E : Type*) := ℕ × ℕ × (E→ℂ)

def separatedPolyEvalDot (H J : E→ℂ) (Q μ : ℝ) :
    List (SeparatedPolyTermDot E) → E→ℂ :=
  List.rec (fun _ => 0) (fun t _ ih p =>
    (Q:ℂ)^t.1*(μ:ℂ)^t.2.1*t.2.2 p*Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)+ih p)

def separatedPolyDiffDot (H J : E→ℂ) (e : E) :
    List (SeparatedPolyTermDot E) → List (SeparatedPolyTermDot E) :=
  List.rec [] (fun t _ ih =>
    (t.1,t.2.1,separatedDirectionalDot t.2.2 e)::
    (t.1+1,t.2.1,fun p => t.2.2 p*separatedDirectionalDot H e p)::
    (t.1,t.2.1+1,fun p => t.2.2 p*separatedDirectionalDot J e p)::ih)

def separatedPolyQDiffDot (H : E→ℂ) (e : E) :
    List (SeparatedPolyTermDot E) → List (SeparatedPolyTermDot E) :=
  List.rec [] (fun t _ ih =>
    (t.1,t.2.1,separatedDirectionalDot t.2.2 e)::
    (t.1+1,t.2.1,fun p => t.2.2 p*separatedDirectionalDot H e p)::ih)

def separatedPolyMulDot (r : E→ℂ) (L : List (SeparatedPolyTermDot E)) :
    List (SeparatedPolyTermDot E) :=
  L.map fun t => (t.1,t.2.1,fun p => r p*t.2.2 p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem separatedPolyEval_cons_dot (H J : E→ℂ) (Q μ : ℝ)
    (k l : ℕ) (c : E→ℂ) (T : List (SeparatedPolyTermDot E)) (p : E) :
    separatedPolyEvalDot H J Q μ ((k,l,c)::T) p =
    (Q:ℂ)^k*(μ:ℂ)^l*c p*Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)+
      separatedPolyEvalDot H J Q μ T p := rfl

private theorem separatedPolyDiff_cons_dot (H J : E→ℂ) (e : E)
    (k l : ℕ) (c : E→ℂ) (T : List (SeparatedPolyTermDot E)) :
    separatedPolyDiffDot H J e ((k,l,c)::T) =
      (k,l,separatedDirectionalDot c e)::
      (k+1,l,fun p => c p*separatedDirectionalDot H e p)::
      (k,l+1,fun p => c p*separatedDirectionalDot J e p)::
      separatedPolyDiffDot H J e T := rfl

private theorem separatedPolyQDiff_cons_dot (H : E→ℂ) (e : E)
    (k l : ℕ) (c : E→ℂ) (T : List (SeparatedPolyTermDot E)) :
    separatedPolyQDiffDot H e ((k,l,c)::T) =
      (k,l,separatedDirectionalDot c e)::
      (k+1,l,fun p => c p*separatedDirectionalDot H e p)::
      separatedPolyQDiffDot H e T := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem separatedPolyMul_cons_dot (r c : E→ℂ) (k l : ℕ) (T : List (SeparatedPolyTermDot E)) :
    separatedPolyMulDot r ((k,l,c)::T) = (k,l,fun p => r p*c p)::separatedPolyMulDot r T := rfl

def separatedPolyGoodDot (M : ℕ) (L : List (SeparatedPolyTermDot E)) : Prop :=
  ∀ t∈L, t.2.1≤M ∧ ContDiff ℝ ∞ t.2.2

theorem separatedPolyEval_smooth_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (Q μ : ℝ) {M : ℕ} (L : List (SeparatedPolyTermDot E))
    (hL : separatedPolyGoodDot M L) :
    ContDiff ℝ ∞ (separatedPolyEvalDot H J Q μ L) := by
  induction L with
  | nil => exact contDiff_const
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hc := (hL (k,l,c) (by simp)).2
    have hT : separatedPolyGoodDot M T := fun a ha => hL a (by simp [ha])
    have hE : ContDiff ℝ ∞ (fun p => Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)) :=
      ((contDiff_const.mul hH).add (contDiff_const.mul hJ)).cexp
    exact (((contDiff_const.mul hc).mul hE).add (ih hT))

theorem separatedPolyDiff_good_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (e : E) {M : ℕ} (L : List (SeparatedPolyTermDot E))
    (hL : separatedPolyGoodDot M L) :
    separatedPolyGoodDot (M+1) (separatedPolyDiffDot H J e L) := by
  induction L with
  | nil => intro a ha; simp [separatedPolyDiffDot] at ha
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hc := hL (k,l,c) (by simp)
    have hT : separatedPolyGoodDot M T := fun a ha => hL a (by simp [ha])
    intro a ha
    simp only [separatedPolyDiffDot,List.mem_cons] at ha
    rcases ha with rfl|rfl|rfl|ha
    · exact ⟨by simpa using hc.1.trans (Nat.le_succ M),
        separatedDirectional_smooth_dot hc.2 e⟩
    · exact ⟨by simpa using hc.1.trans (Nat.le_succ M),
        hc.2.mul (separatedDirectional_smooth_dot hH e)⟩
    · exact ⟨by simpa using Nat.succ_le_succ hc.1,
        hc.2.mul (separatedDirectional_smooth_dot hJ e)⟩
    · exact ih hT a ha

theorem separatedPolyQDiff_good_dot {H : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (e : E) {M : ℕ} (L : List (SeparatedPolyTermDot E))
    (hL : separatedPolyGoodDot M L) :
    separatedPolyGoodDot M (separatedPolyQDiffDot H e L) := by
  induction L with
  | nil => intro a ha; simp [separatedPolyQDiffDot] at ha
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hc := hL (k,l,c) (by simp)
    have hT : separatedPolyGoodDot M T := fun a ha => hL a (by simp [ha])
    intro a ha
    simp only [separatedPolyQDiffDot,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact ⟨hc.1,separatedDirectional_smooth_dot hc.2 e⟩
    · exact ⟨hc.1,hc.2.mul (separatedDirectional_smooth_dot hH e)⟩
    · exact ih hT a ha

theorem separatedPolyMul_good_dot {r : E→ℂ} (hr : ContDiff ℝ ∞ r)
    {M : ℕ} (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L) :
    separatedPolyGoodDot M (separatedPolyMulDot r L) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact ⟨(hL t ht).1,hr.mul (hL t ht).2⟩

theorem separatedPolyMul_eval_dot (r H J : E→ℂ) (Q μ : ℝ)
    (L : List (SeparatedPolyTermDot E)) (p : E) :
    separatedPolyEvalDot H J Q μ (separatedPolyMulDot r L) p =
      r p*separatedPolyEvalDot H J Q μ L p := by
  induction L with
  | nil => simp [separatedPolyMulDot,separatedPolyEvalDot]
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    simp only [separatedPolyMul_cons_dot,separatedPolyEval_cons_dot]
    rw [ih]
    ring

theorem separatedPolyDiff_line_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (Q μ : ℝ) {M : ℕ}
    (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L)
    (p e : E) (g : ℝ) :
    HasDerivAt (fun x : ℝ => separatedPolyEvalDot H J Q μ L (p+x•e))
      (separatedPolyEvalDot H J Q μ (separatedPolyDiffDot H J e L) (p+g•e)) g := by
  induction L with
  | nil => exact hasDerivAt_const g 0
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hc := (hL (k,l,c) (by simp)).2
    have hT : separatedPolyGoodDot M T := fun a ha => hL a (by simp [ha])
    have hE := (((separatedDirectional_line_dot hH p e g).const_mul (Q:ℂ)).add
      ((separatedDirectional_line_dot hJ p e g).const_mul (μ:ℂ))).cexp
    have hTerm := ((separatedDirectional_line_dot hc p e g).const_mul
      ((Q:ℂ)^k*(μ:ℂ)^l)).mul hE
    convert hTerm.add (ih hT) using 1
    · rfl
    · simp only [separatedPolyEval_cons_dot,separatedPolyDiff_cons_dot,pow_succ,Pi.add_apply]
      ring

theorem separatedPolyDiff_directional_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (Q μ : ℝ) {M : ℕ}
    (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L) (p e : E) :
    separatedDirectionalDot (separatedPolyEvalDot H J Q μ L) e p =
      separatedPolyEvalDot H J Q μ (separatedPolyDiffDot H J e L) p := by
  have h₁ := separatedDirectional_line_dot
    (separatedPolyEval_smooth_dot hH hJ Q μ L hL) p e 0
  have h₂ := separatedPolyDiff_line_dot hH hJ Q μ L hL p e 0
  simpa only [zero_smul,add_zero] using h₁.unique h₂

theorem separatedPolyQDiff_eval_dot (H : E→ℂ) (Q μ : ℝ)
    (L : List (SeparatedPolyTermDot E)) (p e : E) :
    separatedPolyEvalDot H 0 Q μ (separatedPolyDiffDot H 0 e L) p =
      separatedPolyEvalDot H 0 Q μ (separatedPolyQDiffDot H e L) p := by
  induction L with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hz : separatedDirectionalDot (0:E→ℂ) e p=0 := by
      simp [separatedDirectionalDot,Pi.zero_def]
    simp only [separatedPolyDiff_cons_dot,separatedPolyQDiff_cons_dot,separatedPolyEval_cons_dot,hz,
      mul_zero,zero_mul,zero_add]
    rw [ih]

theorem separatedPolyQDiff_line_dot {H : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (Q μ : ℝ) {M : ℕ} (L : List (SeparatedPolyTermDot E))
    (hL : separatedPolyGoodDot M L) (p e : E) (g : ℝ) :
    HasDerivAt (fun x : ℝ => separatedPolyEvalDot H 0 Q μ L (p+x•e))
      (separatedPolyEvalDot H 0 Q μ (separatedPolyQDiffDot H e L) (p+g•e)) g := by
  have hh := separatedPolyDiff_line_dot hH (contDiff_const : ContDiff ℝ ∞ (0:E→ℂ))
    Q μ L hL p e g
  change HasDerivAt (fun x : ℝ => separatedPolyEvalDot H (0:E→ℂ) Q μ L (p+x•e))
    (separatedPolyEvalDot H 0 Q μ (separatedPolyDiffDot H 0 e L) (p+g•e)) g at hh
  rw [separatedPolyQDiff_eval_dot H Q μ L (p+g•e) e] at hh
  exact hh

/-- Multiplication by the angular exponential is delayed until after
all g integrations by parts. It does not change polynomial degrees
until X/Y derivatives are actually taken. -/
theorem separatedPoly_add_angular_dot (H J : E→ℂ) (Q μ : ℝ)
    (L : List (SeparatedPolyTermDot E)) (p : E) :
    separatedPolyEvalDot H J Q μ L p =
      separatedPolyEvalDot H 0 Q μ L p*Complex.exp ((μ:ℂ)*J p) := by
  induction L with
  | nil => simp [separatedPolyEvalDot]
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    simp only [separatedPolyEval_cons_dot,Pi.zero_apply,mul_zero,add_zero,Complex.exp_add,add_mul]
    rw [ih]
    ring

/-- A fixed-order polynomial derivative term has its q² power absorbed
by the actual separated Gaussian. Its angular-scale degree is bounded
only by the number of subsequent root derivatives. -/
theorem separatedPoly_uniform_bound_dot {H J : E→ℂ} {δ : ℝ}
    (hδ : 0 < δ) (K : Set E) (hK : IsCompact K)
    (hHneg : ∀ p∈K,(H p).re ≤ -δ) (hJre : ∀ p∈K,(J p).re=0)
    {M : ℕ} (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q μ, 0 ≤ Q → 0 ≤ μ → ∀ p∈K,
      ‖separatedPolyEvalDot H J Q μ L p‖ ≤ C*(1+μ)^M := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp [separatedPolyEvalDot]⟩
  | cons t T ih =>
    rcases t with ⟨k,l,c⟩
    have hc := hL (k,l,c) (by simp)
    have hT : separatedPolyGoodDot M T := fun a ha => hL a (by simp [ha])
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.2.continuous.continuousOn
    obtain ⟨D,hD,hDB⟩ := ih hT
    let W := |C| * ((k.factorial:ℝ)/δ^k)
    have hW : 0 ≤ W := by unfold W; positivity
    refine ⟨W+D,add_nonneg hW hD,?_⟩
    intro Q μ hQ hμ p hp
    have hExp : ‖Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)‖ ≤ Real.exp (-δ*Q) := by
      simp only [Complex.norm_exp,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hJre p hp,mul_zero,add_zero]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (hHneg p hp) hQ]
    have hP : μ^l ≤ (1+μ)^M := by
      apply (pow_le_pow_left₀ hμ (by linarith : μ≤1+μ) l).trans
      exact pow_le_pow_right₀ (by linarith : 1≤1+μ) hc.1
    have hcp : ‖c p‖ ≤ |C| := (hC p hp).trans (le_abs_self C)
    have hterm : ‖(Q:ℂ)^k*(μ:ℂ)^l*c p*
        Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)‖ ≤ W*(1+μ)^M := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hQ,
        Real.norm_of_nonneg hμ]
      calc
        _ = (Q^k*‖Complex.exp ((Q:ℂ)*H p+(μ:ℂ)*J p)‖)*(‖c p‖*μ^l) := by ring
        _ ≤ (Q^k*Real.exp (-δ*Q))*(|C| * (1+μ)^M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hExp (by positivity))
            (mul_le_mul hcp hP (by positivity) (abs_nonneg _))
            (by positivity) (by positivity)
        _ ≤ ((k.factorial:ℝ)/δ^k)*(|C| * (1+μ)^M) :=
          mul_le_mul_of_nonneg_right (separatedPolynomial_exp_absorb_dot hδ hQ k) (by positivity)
        _ = _ := by unfold W; ring
    change ‖_ + _‖ ≤ _
    apply (norm_add_le _ _).trans
    calc
      _ ≤ W*(1+μ)^M+D*(1+μ)^M := add_le_add hterm (hDB Q μ hQ hμ p hp)
      _ = _ := by ring

end

#print axioms separatedDirectional_smooth_dot
#print axioms separatedDirectional_line_dot
#print axioms separatedPolyEval_smooth_dot
#print axioms separatedPolyDiff_good_dot
#print axioms separatedPolyQDiff_good_dot
#print axioms separatedPolyMul_good_dot
#print axioms separatedPolyMul_eval_dot
#print axioms separatedPolyDiff_line_dot
#print axioms separatedPolyDiff_directional_dot
#print axioms separatedPolyQDiff_eval_dot
#print axioms separatedPolyQDiff_line_dot
#print axioms separatedPoly_add_angular_dot
#print axioms separatedPoly_uniform_bound_dot

end Wigner.Opposing.Tube
