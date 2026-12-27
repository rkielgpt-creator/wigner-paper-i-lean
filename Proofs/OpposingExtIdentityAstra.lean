module
public import OpposingExtSupport

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingGlobal (tubeCoordinate)
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

variable {e L l c M q z u : ℝ}

theorem moved_time (e M q u z : ℝ) :
    center (shearB e) (q*z)+q*u =
      2+1*q*move (shearB e) (params M q u) z := by
  dsimp only [move,params]
  rw [one_mul,mul_add,Wide.drift_identity (shear_pos e)]
  ring

theorem Scale.cut_eq (s : Scale e L l c M q) (ha : (M*q)⁻¹ ≤ 4*c)
    (hu : |u| ≤ 4*c) (hz : z ∈ Icc (1/2:ℝ) 2) (χ : ℝ → ℝ) :
    mask e L l c M q (chart (shearB e) q (z,u)) *
      (χ (tubeCoordinate e (chart (shearB e) q (z,u))):ℂ) =
    (outer L M q u:ℂ)*(cut l c χ (params M q u,z):ℂ) := by
  have h₀ := s.setup ha
  have hz' : z ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hk := move_bound h₀ hu hz'
  have hq : (1:ℝ)*q ≤ 1/4 := by linarith only [s.q_small]
  have ht : 0 < center (shearB e) (q*z)+q*u := by
    rw [moved_time e M]
    exact zero_lt_one.trans_le (h₀.stamp_range hq hk)
  have hf : 1/4 ≤ |z| := by linarith only [hz.1,le_abs_self z]
  rw [s.mask_eq (lt_of_lt_of_le (by norm_num) hz.1) ht,h₀.time_eq hz.1]
  dsimp only [tubeCoordinate,chart,cut,params]
  rw [abs_of_pos ht,add_sub_cancel_left,Wide.reciprocal_eq (by norm_num) hf,
    ← div_eq_mul_inv,div_div,smoothTransition.one_of_one_le (by linarith only [hz.1])]
  push_cast
  ring

private theorem rearrange (A B e x d y a f z g h : ℂ) (he : x*z = Complex.exp 1*g*h) :
    A*B*(e*x*d/y)*(a*f*z) = (a*A)*(B*(e*Complex.exp 1*d/y)*f*g*h) := by
  calc
    _ = A*B*(e*d/y)*(a*f)*(x*z) := by ring
    _ = _ := by rw [he]; ring

theorem Scale.pulled_eq (s : Scale e L l c M q) (ha : (M*q)⁻¹ ≤ 4*c)
    (hu : |u| ≤ 4*c) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (z : ℝ) :
    pulled e L l c M q j χ X Y (z,u) =
      (((q:ℂ)^2)⁻¹ * outer L M q u) * temporal e M l c q u j χ X Y z := by
  by_cases hz : z ∈ Icc (1/2:ℝ) 2
  swap
  · have h₁ : pulled e L l c M q j χ X Y (z,u) = 0 :=
      by_contra fun h => hz (s.pulled_support h).1
    have h₂ : amplitude e l c j χ (params M q u) X Y z = 0 :=
      by_contra fun h => hz (amplitude_support h)
    rw [h₁,temporal,h₂,zero_mul,mul_zero]
  have h₀ := s.setup ha
  have hz' : z ∈ band := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  let k := move (shearB e) (params M q u) z
  have hk := move_bound h₀ hu hz'
  have hq : (1:ℝ)*q ≤ 1/4 := by linarith only [s.q_small]
  have he : args e (params M q u,z) = ((q,q,(M*q)⁻¹,0,0),z,k) := rfl
  have hspec : Wide.spectator e j (args e (params M q u,z)) =
      Wide.spectator e j (Wide.key L c M q 1,z,k) := by
    rw [he]
    simp only [Wide.spectator,Wide.freq,Wide.stamp,Wide.key,one_mul]
  have hpre : Wide.prefactor e (args e (params M q u,z)) =
      Wide.prefactor e (Wide.key L c M q 1,z,k) := rfl
  rw [pulled,exteriorKernel,lowWeight,s.cut_eq ha hu hz χ,temporal,oscillation_eq _ _ _ _ _ _ hz',
    amplitude,scalar,hspec,hpre,h₀.spectator_eq hq hz hk j]
  dsimp only [chart,tubeWeight,gaussianKernel]
  rw [moved_time e M,h₀.prefactor_eq hz k]
  exact rearrange _ _ _ _ _ _ _ _ _ _ _ (h₀.cartesian (k:=k) hz X Y)

#print axioms moved_time
#print axioms Scale.cut_eq
#print axioms Scale.pulled_eq
end Wigner.Opposing.Tube.Ext
