module
public import OpposingLowWeighted

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {f : ι → Params} {H : ι → Amp}

variable {e δ₀ L : ℝ} {χ : ℝ → ℂ}

theorem Cutoffs.dress (hc : Cutoffs a b c d H) (hb : Band (shearB e) δ μ)
    (hd : 2*δ₀ ≤ δ) (hs : δ₀ ≤ 1/(8*shearB e)) (hv : ∀ i, Shell δ₀ L (f i))
    (hχ : ContDiff ℝ ∞ χ) (j : ℕ) (n : ι → ℕ) :
    Cutoffs a b c d (fun i => dressed e j χ (n i) (f i) (H i)) := by
  have hbox : IsCompact (basicBox a b c d) := isCompact_Icc.prod (box.compact _ _ _ _)
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.1) := contDiff_fst.comp contDiff_snd
  have hm : MapsTo (fun p : ℝ × Plane => p.2.1) (basicBox a b c d) (Icc (1/2:ℝ) 2) :=
    fun _ hp => hp.2.1
  have ht := tube_control hb
    (fun i => ((hv i).valid (by linarith [hb.small])).mono hd) hχ
  have hw := weight_control hb hd hs hv j
  have he := Control.const (basicBox a b c d) (u:=fun i => wave (-(n i:ℝ)*(f i).theta))
    zero_le_one (fun i => (norm_wave _).le)
  have h₁ := hc.times (F:=fun i z _ _ => (f i).tube e χ z) (ht.pull hbox hz hm)
  have h₂ := h₁.times (F:=fun i _ _ _ => wave (-(n i:ℝ)*(f i).theta)) he
  exact h₂.times (F:=fun i z _ _ => (f i).weight e j z) (hw.pull hbox hz hm)

theorem Shell.tiny {s : Params} (h : Shell δ L s) {r₀ : ℝ}
    (hr : s.rho ≤ r₀) (he : s.eta ≤ K*s.rho) :
    Tiny (2*K) r₀ s := by
  refine ⟨hr,?_⟩
  rw [Params.detune,abs_mul,abs_of_pos h.eta,mul_comm,mul_assoc]
  exact mul_le_mul h.g.2 he h.eta.le (by norm_num)

theorem small_kappa_time {s : Params} (h : Shell δ L s)
    (ht : s.lambda*s.eta^2 ≤ 1) :
    √s.M ≤ s.rho/s.eta := by
  have hl : 0 ≤ s.lambda := mul_nonneg (zero_le_one.trans h.R) h.q.le
  rw [Params.M,Real.sqrt_mul hl,sqrt_sq h.rho.le]
  have hh : √s.lambda*s.eta ≤ 1 := by
    have h₁ := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_mul hl,sqrt_sq h.eta.le,sqrt_one] at h₁
  apply (le_div_iff₀ h.eta).mpr
  rw [mul_right_comm]
  exact mul_le_of_le_one_left h.rho.le hh

def ShellBounds (a b e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (n : ι → ℕ) (f : ι → Params)
    (H : ι → Amp) (v : Params → ℝ) :=
  ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (shellKernel e j χ (n i) (f i) (H i)) (C*v (f i))

/-- The full scalar and Gaussian factors are included. This is the
per-angle temporal estimate before angular harmonic cancellation. -/
theorem shell (hp : Panel a b c d r) (e : ℝ) (hK : 0 ≤ K) :
    ∃ δ₀ r₀, 0 < δ₀ ∧ 0 < r₀ ∧
      ∀ (ι : Type) (f : ι → Params) (H : ι → Amp) (j : ℕ) (n : ι → ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell δ₀ L (f i)) → Cutoffs a b c d H → ContDiff ℝ ∞ χ →
      ShellBounds a b e j χ n f H (fun s => √s.M) ∧
      ((∀ i, (f i).rho = 1) → ShellBounds a b e j χ n f H (fun s => min 1 (√s.M))) ∧
      ((∀ i, (f i).rho ≤ r₀ ∧ (f i).eta ≤ K*(f i).rho) →
        ShellBounds a b e j χ n f H (fun s => min 1 (√s.M))) ∧
      ((∀ i, (f i).lambda*(f i).eta^2 ≤ 1) →
        ShellBounds a b e j χ n f H (fun s => s.rho/s.eta)) := by
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  obtain ⟨v,r₀,hv,hr,hh⟩ := fixed_angle hp (shear_pos e)
    (show 0 ≤ 2*K by positivity)
  let δ₀ := min (min (δ/2) (v/2)) (1/(8*shearB e))
  have hd : 2*δ₀ ≤ δ := by
    have hu : δ₀ ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hd' : 2*δ₀ ≤ v := by
    have hu : δ₀ ≤ v/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ : δ₀ ≤ 1 := by linarith [hb.small]
  have ht := shear_pos e
  refine ⟨δ₀, r₀,lt_min (lt_min (half_pos hb.radius) (half_pos hv)) (by positivity),hr,?_⟩
  intro ι f H j n L χ ha hc hχ
  have hctrl := hc.dress hb hd (min_le_right _ _) ha hχ j n
  obtain ⟨h₁,h₂,h₃⟩ := hh ι f _ (fun i => ((ha i).valid hδ).mono hd') hctrl
  have he (i : ι) := (ha i).kernel_eq hb (((ha i).valid hδ).mono hd) j χ (n i) (H i)
  unfold ShellBounds
  simp_rw [he]
  refine ⟨h₁,h₂,fun hn => h₃ (fun i => (ha i).tiny (hn i).1 (hn i).2),?_⟩
  intro hs
  obtain ⟨C,hC,hb'⟩ := h₁
  exact ⟨C,hC,fun i => (hb' i).mono (mul_le_mul_of_nonneg_left (small_kappa_time (ha i) (hs i))
    (zero_le_one.trans hC))⟩

#print axioms shell

end Flandrin.OpposingTemporal.Stationary.Low
