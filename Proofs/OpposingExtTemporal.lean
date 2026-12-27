module
public import OpposingExtWindow

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Metric MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingCutoff
open Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped ContDiff

def oscillation (e M q u : ℝ) (X Y : Four) (z : ℝ) :=
  wave (M*q*total X Y * phase (shearB e) ((params M q u,data X Y),z))

def temporal (e M l c q u : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (z : ℝ) :=
  amplitude e l c j χ (params M q u) X Y z * oscillation e M q u X Y z

theorem oscillation_eq (e M q u : ℝ) (X Y : Four) {z : ℝ} (hz : z ∈ band) :
    oscillation e M q u X Y z =
      Wide.cartWave (shearB e) ((M*q)⁻¹) 1 (M*q) (P q X Y) (coord Y)
        (z,move (shearB e) (params M q u) z) := by
  have h := phase_eq (shearB e) (params M q u) X Y hz
  unfold oscillation Wide.cartWave
  dsimp only
  rw [mul_assoc (M*q),← h]
  rfl

theorem temporal_continuous {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e M l c q : ℝ) (j : ℕ) (X Y : Four) :
    Continuous (fun p : ℝ × ℝ => temporal e M l c q p.2 j χ X Y p.1) := by
  have hh : Continuous (fun p : ℝ × ℝ => params M q p.2) := by unfold params; fun_prop
  have ha := (scalar_smooth hχ e l c j).continuous.comp (hh.prodMk continuous_fst)
  have hg := (attenuation_smooth (shear_pos e)).continuous.comp
    ((hh.prodMk (continuous_const (y:=data X Y))).prodMk continuous_fst)
  have hf := (phase_smooth (shear_pos e)).continuous.comp
    ((hh.prodMk (continuous_const (y:=data X Y))).prodMk continuous_fst)
  have he (p : ℝ × ℝ) : gaussian (shearB e) (params M q p.2) X Y p.1 =
      Complex.exp ((total X Y:ℂ)*attenuation (shearB e) ((params M q p.2,data X Y),p.1)) :=
    congrArg Complex.exp (attenuation_eq _ _ _ _ _)
  unfold temporal amplitude oscillation
  simp_rw [he]
  exact (ha.mul (continuous_const.mul hg).cexp).mul
    (wave_continuous.comp (continuous_const.mul hf))

theorem temporal_estimate {e δ μ A a R s T d u v : ℝ}
    (w : RetainedWindows e δ μ A a R s T d u v) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {c : ℝ}, c ≤ c₁ → ∀ (l : ℝ) (j : ℕ) {χ : ℝ → ℝ},
      ContDiff ℝ ∞ χ → ∃ D : ℝ, 0 ≤ D ∧ ∀ {L M q t : ℝ}, Wide.Setup e L c M q 1 →
      (M*q)⁻¹ ≤ 4*c → |t| ≤ 4*c → ∀ X Y : Four, exteriorMask s a R T Y X ≠ 0 →
      ‖∫ z in band, temporal e M l c q t j χ X Y z‖ ≤
        D/(M*q)^3*Wide.weight X*Wide.weight Y := by
  obtain ⟨r,H,hr,_,hH,h⟩ := exterior_inverse w 3
  refine ⟨r/4,by positivity,?_⟩
  intro c hc l j χ hχ
  obtain ⟨B,hB,hb⟩ := amplitude_jets hχ e l c j 3
  let D := B*(H*2^3)^3*(3-3/8)
  have hD : 0 ≤ D := by unfold D; have hs : (0:ℝ) ≤ 3-3/8 := (by norm_num); positivity
  refine ⟨D,hD,?_⟩
  intro L M q t s₀ ha ht X Y hm
  have hp := closedBall_subset_closedBall (by linarith only [hc] : 4*c ≤ r)
    (parameter_size s₀ ha ht)
  have hi := h _ hp X Y hm
  have hx := Wide.weight_pos X
  have hy := Wide.weight_pos Y
  have hM := zero_lt_one.trans_le s₀.scale
  have hq := s₀.time
  have hh : 1 ≤ total X Y := by unfold total; linarith only [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]
  have hL : 0 < M*q*total X Y := by positivity
  have hu := hi.ibp (A:=amplitude e l c j χ (params M q t) X Y)
    (θ:=fun z => M*q*total X Y*phase (shearB e) ((params M q t,data X Y),z))
    hH (show 0 ≤ B*Wide.weight X*Wide.weight Y by positivity) hL.ne'
    Wide.band_plus.ordered (Subset.refl _) (isClosed_Icc (a:=(1/2:ℝ)) (b:=2))
    (by norm_num) (by norm_num)
    (fun z hz => by_contra fun hn => hz (amplitude_support hn))
    (amplitude_smooth hχ _ _ _ _ _ _ _)
    (fun z _ => (phase_derivative (shear_pos e) ((params M q t,data X Y),z)).const_mul _)
    (hb s₀ ha ht X Y)
  rw [abs_of_pos hL] at hu
  refine hu.trans ?_
  calc
    _ = D/(M*q*total X Y)^3*Wide.weight X*Wide.weight Y := by unfold D; ring
    _ ≤ _ := by
      have hle := le_mul_of_one_le_right (mul_pos hM hq).le hh
      gcongr

#print axioms oscillation_eq
#print axioms temporal_continuous
#print axioms temporal_estimate
end Wigner.Opposing.Tube.Ext
