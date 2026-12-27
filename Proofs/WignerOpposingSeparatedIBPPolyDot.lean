module
public import WignerOpposingSeparatedPolyJetsDot
public import WignerOpposingTubeArbitraryIBPDot
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! All post-g-integration amplitude derivatives are actual recurrence
derivatives. Roots are differentiated only after multiplication by the
angular oscillation. Smooth directional derivatives commute, and the
compact support of the actual initial amplitude is preserved. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Filter Real
open scoped ContDiff Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def separatedGIBPFamilyDot (r H B : E→ℂ) (Q : ℝ) (e : E) :
    ℕ → E→ℂ :=
  Nat.rec (fun p => B p*Complex.exp ((Q:ℂ)*H p))
    (fun _ ih => separatedDirectionalDot (fun p => r p*ih p) e)

def separatedGIBPPolyDot (r H B : E→ℂ) (e : E) :
    ℕ → List (SeparatedPolyTermDot E) :=
  Nat.rec [(0,0,B)] (fun _ ih => separatedPolyQDiffDot H e (separatedPolyMulDot r ih))

theorem separatedGIBPFamily_smooth_dot {r H B : E→ℂ} (hr : ContDiff ℝ ∞ r)
    (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B) (Q : ℝ) (e : E) (n : ℕ) :
    ContDiff ℝ ∞ (separatedGIBPFamilyDot r H B Q e n) := by
  induction n with
  | zero => exact hB.mul (contDiff_const.mul hH).cexp
  | succ n ih => exact separatedDirectional_smooth_dot (hr.mul ih) e

theorem separatedGIBPPoly_good_dot {r H B : E→ℂ} (hr : ContDiff ℝ ∞ r)
    (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B) (e : E) (n : ℕ) :
    separatedPolyGoodDot 0 (separatedGIBPPolyDot r H B e n) := by
  induction n with
  | zero =>
    intro a ha
    change a ∈ ([(0,0,B)] : List (SeparatedPolyTermDot E)) at ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨le_rfl,hB⟩
  | succ n ih =>
    exact separatedPolyQDiff_good_dot hH e _
      (separatedPolyMul_good_dot hr _ ih)

theorem separatedGIBPPoly_eval_dot {r H B : E→ℂ} (hr : ContDiff ℝ ∞ r)
    (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B) (Q μ : ℝ) (e : E) (n : ℕ) :
    separatedPolyEvalDot H 0 Q μ (separatedGIBPPolyDot r H B e n) =
      separatedGIBPFamilyDot r H B Q e n := by
  induction n with
  | zero =>
    funext p
    simp [separatedPolyEvalDot,separatedGIBPPolyDot,separatedGIBPFamilyDot]
  | succ n ih =>
    funext p
    let L := separatedPolyMulDot r (separatedGIBPPolyDot r H B e n)
    have hL : separatedPolyGoodDot 0 L :=
      separatedPolyMul_good_dot hr _ (separatedGIBPPoly_good_dot hr hH hB e n)
    have h₁ := separatedPolyDiff_directional_dot hH
      (contDiff_const : ContDiff ℝ ∞ (0:E→ℂ)) Q μ L hL p e
    change separatedDirectionalDot (separatedPolyEvalDot H (0:E→ℂ) Q μ L) e p =
        separatedPolyEvalDot H (0:E→ℂ) Q μ (separatedPolyDiffDot H (0:E→ℂ) e L) p at h₁
    rw [separatedPolyQDiff_eval_dot H Q μ L p e] at h₁
    have hMul : separatedPolyEvalDot H 0 Q μ L =
        fun p => r p*separatedGIBPFamilyDot r H B Q e n p := by
      funext p
      unfold L
      rw [separatedPolyMul_eval_dot,ih]
    rw [hMul] at h₁
    exact h₁.symm

/-- Exact equality to the existing one-dimensional g-IBP recurrence. -/
theorem separatedGIBPFamily_slice_dot {r H B : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    (Q : ℝ) (p e : E) (n : ℕ) (g : ℝ) :
    separatedGIBPFamilyDot r H B Q e n (p+g•e) =
      ibpAux (fun x : ℝ => r (p+x•e))
        (fun x : ℝ => B (p+x•e)*Complex.exp ((Q:ℂ)*H (p+x•e))) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change separatedDirectionalDot (fun q => r q*separatedGIBPFamilyDot r H B Q e n q)
      e (p+g•e) = deriv _ g
    have hF := hr.mul (separatedGIBPFamily_smooth_dot hr hH hB Q e n)
    have h := (separatedDirectional_line_dot hF p e g).deriv
    -- Use the recurrence equality as functions of the g chart, not
    -- only at the final evaluation point.
    have heq : (fun x : ℝ => r (p+x•e)*separatedGIBPFamilyDot r H B Q e n (p+x•e)) =
        fun x : ℝ => r (p+x•e)*
          ibpAux (fun t : ℝ => r (p+t•e))
            (fun t : ℝ => B (p+t•e)*Complex.exp ((Q:ℂ)*H (p+t•e))) n x := by
      funext x
      rw [ih x]
    rw [heq] at h
    exact h.symm

theorem separatedDirectional_support_dot {f : E→ℂ} {S : Set E} (hS : IsClosed S)
    (hf : ∀ p∉S, f p=0) (e : E) :
    ∀ p∉S, separatedDirectionalDot f e p=0 := by
  intro p hp
  have h : f =ᶠ[𝓝 p] (fun _ => (0:ℂ)) := by
    filter_upwards [hS.isOpen_compl.mem_nhds hp] with q hq
    exact hf q hq
  unfold separatedDirectionalDot
  rw [h.fderiv_eq]
  simp

theorem separatedGIBPFamily_support_dot (r H B : E→ℂ) (Q : ℝ) (e : E) (n : ℕ)
    {S : Set E} (hS : IsClosed S) (hB : ∀ p∉S,B p=0) :
    ∀ p∉S,separatedGIBPFamilyDot r H B Q e n p=0 := by
  induction n with
  | zero => intro p hp; simp [separatedGIBPFamilyDot,hB p hp]
  | succ n ih =>
    exact separatedDirectional_support_dot hS
      (fun p hp => by
        change r p*separatedGIBPFamilyDot r H B Q e n p=0
        rw [ih p hp,mul_zero]) e

theorem separatedDirectional_second_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f)
    (d e p : E) :
    separatedDirectionalDot (separatedDirectionalDot f d) e p =
      fderiv ℝ (fderiv ℝ f) p e d := by
  let A : (E→L[ℝ]ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ d
  have h := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) p
  have hh := (A.hasFDerivAt.comp p h.hasFDerivAt).fderiv
  unfold separatedDirectionalDot
  change fderiv ℝ (A ∘ fderiv ℝ f) p e = _
  rw [hh]
  rfl

theorem separatedDirectional_comm_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f)
    (d e : E) :
    separatedDirectionalDot (separatedDirectionalDot f d) e =
      separatedDirectionalDot (separatedDirectionalDot f e) d := by
  funext p
  rw [separatedDirectional_second_dot hf,separatedDirectional_second_dot hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d

def separatedDirectionalPowDot (e : E) : ℕ → (E→ℂ) → E→ℂ :=
  fun n f => Nat.rec f (fun _ ih => separatedDirectionalDot ih e) n

theorem separatedDirectionalPow_smooth_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f)
    (e : E) (n : ℕ) : ContDiff ℝ ∞ (separatedDirectionalPowDot e n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact separatedDirectional_smooth_dot ih e

theorem separatedDirectionalPow_comm_dot {f : E→ℂ} (hf : ContDiff ℝ ∞ f)
    (d e : E) (n : ℕ) :
    separatedDirectionalDot (separatedDirectionalPowDot e n f) d =
      separatedDirectionalPowDot e n (separatedDirectionalDot f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change separatedDirectionalDot (separatedDirectionalDot (separatedDirectionalPowDot e n f) e) d =
      separatedDirectionalDot (separatedDirectionalPowDot e n (separatedDirectionalDot f d)) e
    rw [separatedDirectional_comm_dot (separatedDirectionalPow_smooth_dot hf e n) e d,ih]

theorem separatedDirectionalPow_support_dot (f : E→ℂ) (e : E) (n : ℕ)
    {S : Set E} (hS : IsClosed S) (hf : ∀ p∉S,f p=0) :
    ∀ p∉S,separatedDirectionalPowDot e n f p=0 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact separatedDirectional_support_dot hS ih e

def separatedPolyPowDot (H J : E→ℂ) (e : E) :
    ℕ → List (SeparatedPolyTermDot E) → List (SeparatedPolyTermDot E) :=
  fun n L => Nat.rec L (fun _ ih => separatedPolyDiffDot H J e ih) n

theorem separatedPolyPow_good_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (e : E) (n : ℕ) {M : ℕ}
    (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L) :
    separatedPolyGoodDot (M+n) (separatedPolyPowDot H J e n L) := by
  induction n with
  | zero => simpa [separatedPolyPowDot] using hL
  | succ n ih =>
    simpa only [Nat.add_succ,separatedPolyPowDot] using
      separatedPolyDiff_good_dot hH hJ e _ ih

theorem separatedPolyPow_eval_dot {H J : E→ℂ} (hH : ContDiff ℝ ∞ H)
    (hJ : ContDiff ℝ ∞ J) (Q μ : ℝ) (e : E) (n : ℕ) {M : ℕ}
    (L : List (SeparatedPolyTermDot E)) (hL : separatedPolyGoodDot M L) :
    separatedPolyEvalDot H J Q μ (separatedPolyPowDot H J e n L) =
      separatedDirectionalPowDot e n (separatedPolyEvalDot H J Q μ L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext p
    have hh := separatedPolyDiff_directional_dot hH hJ Q μ
      (separatedPolyPowDot H J e n L)
      (separatedPolyPow_good_dot hH hJ e n L hL) p e
    rw [ih] at hh
    exact hh.symm

def separatedPostAngularDot (r H B J : E→ℂ) (Q μ : ℝ) (eg : E) (N : ℕ) (p : E) : ℂ :=
  separatedGIBPFamilyDot r H B Q eg N p*Complex.exp ((μ:ℂ)*J p)

theorem separatedPostAngular_smooth_dot {r H B J : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    (hJ : ContDiff ℝ ∞ J) (Q μ : ℝ) (eg : E) (N : ℕ) :
    ContDiff ℝ ∞ (separatedPostAngularDot r H B J Q μ eg N) :=
  (separatedGIBPFamily_smooth_dot hr hH hB Q eg N).mul (contDiff_const.mul hJ).cexp

theorem separatedPostAngular_support_dot (r H B J : E→ℂ) (Q μ : ℝ) (eg : E) (N : ℕ)
    {S : Set E} (hS : IsClosed S) (hB : ∀ p∉S,B p=0) :
    ∀ p∉S,separatedPostAngularDot r H B J Q μ eg N p=0 := by
  intro p hp
  unfold separatedPostAngularDot
  rw [separatedGIBPFamily_support_dot r H B Q eg N hS hB p hp,zero_mul]

theorem separatedPostAngular_poly_dot {r H B J : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    (Q μ : ℝ) (eg : E) (N : ℕ) :
    separatedPolyEvalDot H J Q μ (separatedGIBPPolyDot r H B eg N) =
      separatedPostAngularDot r H B J Q μ eg N := by
  funext p
  rw [separatedPoly_add_angular_dot,separatedGIBPPoly_eval_dot hr hH hB]
  rfl

/-- All two-by-two root derivative jets: the coefficient of μ is
bounded by the actual number i+j of root derivatives, independent
of the number N of earlier g integrations. Q is absorbed by the
literal Gaussian. -/
theorem separatedPostAngular_mixed_bound_dot {r H B J : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0 < δ)
    (K : Set E) (hK : IsCompact K) (hHneg : ∀ p∈K,(H p).re ≤ -δ)
    (hJre : ∀ p∈K,(J p).re=0) (eg ex ey : E) (N i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q μ, 0 ≤ Q → 0 ≤ μ → ∀ p∈K,
      ‖separatedDirectionalPowDot ey j (separatedDirectionalPowDot ex i
        (separatedPostAngularDot r H B J Q μ eg N)) p‖ ≤ C*(1+μ)^(i+j) := by
  let L := separatedGIBPPolyDot r H B eg N
  let Lx := separatedPolyPowDot H J ex i L
  let Lxy := separatedPolyPowDot H J ey j Lx
  have hL : separatedPolyGoodDot 0 L := separatedGIBPPoly_good_dot hr hH hB eg N
  have hLx : separatedPolyGoodDot i Lx := by
    simpa [Lx] using separatedPolyPow_good_dot hH hJ ex i L hL
  have hLxy : separatedPolyGoodDot (i+j) Lxy :=
    separatedPolyPow_good_dot hH hJ ey j Lx hLx
  obtain ⟨C,hC,hBound⟩ := separatedPoly_uniform_bound_dot hδ K hK hHneg hJre Lxy hLxy
  refine ⟨C,hC,?_⟩
  intro Q μ hQ hμ p hp
  have heq : separatedPolyEvalDot H J Q μ Lxy =
      separatedDirectionalPowDot ey j (separatedDirectionalPowDot ex i
        (separatedPostAngularDot r H B J Q μ eg N)) := by
    unfold Lxy Lx
    rw [separatedPolyPow_eval_dot hH hJ Q μ ey j _ hLx,
      separatedPolyPow_eval_dot hH hJ Q μ ex i L hL]
    unfold L
    rw [separatedPostAngular_poly_dot hr hH hB]
  rw [←heq]
  exact hBound Q μ hQ hμ p hp

end

#print axioms separatedGIBPFamily_smooth_dot
#print axioms separatedGIBPPoly_good_dot
#print axioms separatedGIBPPoly_eval_dot
#print axioms separatedGIBPFamily_slice_dot
#print axioms separatedDirectional_support_dot
#print axioms separatedGIBPFamily_support_dot
#print axioms separatedDirectional_second_dot
#print axioms separatedDirectional_comm_dot
#print axioms separatedDirectionalPow_smooth_dot
#print axioms separatedDirectionalPow_comm_dot
#print axioms separatedDirectionalPow_support_dot
#print axioms separatedPolyPow_good_dot
#print axioms separatedPolyPow_eval_dot
#print axioms separatedPostAngular_smooth_dot
#print axioms separatedPostAngular_support_dot
#print axioms separatedPostAngular_poly_dot
#print axioms separatedPostAngular_mixed_bound_dot

end Wigner.Opposing.Tube
