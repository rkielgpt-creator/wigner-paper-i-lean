module
public import OpposingTemporalEstimate
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
A finite-order symbol calculus for the two-variable oscillatory integral in
Lemma 6.2. Growth is measured on a set containing the amplitude support.
The derivative is in the scaled variables; taking it costs one order of
regularity but no additional factor of the scale.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

abbrev Plane := ℝ × ℝ
abbrev Scalar := Plane → ℂ
def axis (i : Bool) : Plane := if i then (1,0) else (0,1)
def dir (i : Bool) (f : Scalar) : Scalar := fun z => fderiv ℝ f z (axis i)

def Sym (S : Set Plane) (W : Plane → ℝ) (d : ℤ) (C : ℝ) : ℕ → Scalar → Prop :=
  Nat.rec (motive := fun _ => Scalar → Prop)
    (fun f => Continuous f ∧ ∀ z ∈ S, ‖f z‖ ≤ C * W z ^ d)
    (fun _ rec f => rec f ∧ Differentiable ℝ f ∧ ∀ i, rec (dir i f))

variable {S : Set Plane} {W : Plane → ℝ} {d e : ℤ} {C D : ℝ} {n : ℕ} {f g : Scalar}

theorem Sym.zero_iff : Sym S W d C 0 f ↔
    Continuous f ∧ ∀ z ∈ S, ‖f z‖ ≤ C * W z ^ d := Iff.rfl

theorem Sym.succ_iff : Sym S W d C (n+1) f ↔
    Sym S W d C n f ∧ Differentiable ℝ f ∧ ∀ i, Sym S W d C n (dir i f) := Iff.rfl

theorem Sym.restrict (hf : Sym S W d C (n+1) f) : Sym S W d C n f :=
  (succ_iff.mp hf).1

theorem Sym.diff (hf : Sym S W d C (n+1) f) : Differentiable ℝ f :=
  (succ_iff.mp hf).2.1

theorem Sym.derivative (hf : Sym S W d C (n+1) f) (i : Bool) : Sym S W d C n (dir i f) :=
  (succ_iff.mp hf).2.2 i

theorem Sym.basic (hf : Sym S W d C n f) : Sym S W d C 0 f := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact ih hf.restrict

theorem Sym.cont (hf : Sym S W d C n f) : Continuous f := (zero_iff.mp hf.basic).1

theorem Sym.bound (hf : Sym S W d C n f) (z : Plane) (hz : z ∈ S) : ‖f z‖ ≤ C * W z ^ d :=
  (zero_iff.mp hf.basic).2 z hz

theorem Sym.mono (hf : Sym S W d C n f) (hw : ∀ z ∈ S, 1 ≤ W z)
    (hd : d ≤ e) (hC : 0 ≤ C) (hD : C ≤ D) : Sym S W e D n f := by
  induction n generalizing f with
  | zero =>
    refine zero_iff.mpr ⟨hf.cont, fun z hz => (hf.bound z hz).trans ?_⟩
    have hW := hw z hz
    have hW' := zero_le_one.trans hW
    exact mul_le_mul hD (zpow_le_zpow_right₀ hW hd) (by positivity) (hC.trans hD)
  | succ _ ih =>
    exact succ_iff.mpr ⟨ih hf.restrict,hf.diff,fun i => ih (hf.derivative i)⟩

theorem Sym.add (hf : Sym S W d C n f) (hg : Sym S W d D n g) :
    Sym S W d (C+D) n (f+g) := by
  induction n generalizing f g with
  | zero =>
    refine zero_iff.mpr ⟨hf.cont.add hg.cont, fun z hz => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.bound z hz) (hg.bound z hz))
  | succ _ ih =>
    refine succ_iff.mpr ⟨ih hf.restrict hg.restrict,hf.diff.add hg.diff,fun i => ?_⟩
    have he : dir i (f+g) = dir i f + dir i g := by
      funext z
      simp [dir, fderiv_add (hf.diff z) (hg.diff z)]
    rw [he]
    exact ih (hf.derivative i) (hg.derivative i)

theorem Sym.neg (hf : Sym S W d C n f) : Sym S W d C n (-f) := by
  induction n generalizing f with
  | zero =>
    refine zero_iff.mpr ⟨hf.cont.neg, fun z hz => ?_⟩
    rw [Pi.neg_apply, norm_neg]
    exact hf.bound z hz
  | succ _ ih =>
    refine succ_iff.mpr ⟨ih hf.restrict,hf.diff.neg,fun i => ?_⟩
    have he : dir i (-f) = -dir i f := by
      funext z
      simp [dir]
    rw [he]
    exact ih (hf.derivative i)
theorem Sym.sub (hf : Sym S W d C n f) (hg : Sym S W d D n g) :
    Sym S W d (C+D) n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem dir_mul (i : Bool) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dir i (f*g) = dir i f * g + f * dir i g := by
  funext z
  simp [dir,fderiv_mul (hf z) (hg z)]
  ring

theorem Sym.mul (hf : Sym S W d C n f) (hg : Sym S W e D n g)
    (hw : ∀ z ∈ S, 1 ≤ W z) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Sym S W (d+e) (2^n*C*D) n (f*g) := by
  induction n generalizing f g with
  | zero =>
    refine zero_iff.mpr ⟨hf.cont.mul hg.cont, fun z hz => ?_⟩
    have hw' := lt_of_lt_of_le zero_lt_one (hw z hz)
    rw [Pi.mul_apply,norm_mul, zpow_add₀ hw'.ne']
    exact (mul_le_mul (hf.bound z hz) (hg.bound z hz) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  | succ n ih =>
    refine succ_iff.mpr ⟨(ih hf.restrict hg.restrict).mono hw le_rfl (by positivity) ?_,
      hf.diff.mul hg.diff,fun i => ?_⟩
    · rw [pow_succ]
      nlinarith [show 0 ≤ 2^n*C*D by positivity]
    · rw [dir_mul i hf.diff hg.diff,show (2:ℝ)^(n+1)*C*D = 2^n*C*D + 2^n*C*D by ring]
      exact (ih (hf.derivative i) hg.restrict).add (ih hf.restrict (hg.derivative i))

theorem sym_const (S : Set Plane) (W : Plane → ℝ) (n : ℕ) (c : ℂ) (hC : ‖c‖ ≤ C) :
    Sym S W 0 C n (fun _ => c) := by
  induction n generalizing c with
  | zero =>
    exact Sym.zero_iff.mpr ⟨continuous_const,fun _ _ => by simpa using hC⟩
  | succ n ih =>
    refine Sym.succ_iff.mpr ⟨ih c hC,differentiable_const _,fun i => ?_⟩
    rw [show dir i (fun _ => c) = fun _ => 0 by funext z; simp [dir]]
    exact ih 0 (by simpa using (norm_nonneg c).trans hC)

end Flandrin.OpposingTemporal.Stationary
