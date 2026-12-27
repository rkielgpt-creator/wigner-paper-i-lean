module
public import OpposingLowExact
public import OpposingLowEstimate

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff
variable {ι : Type} {e a b c d r δ μ A δ₀ L : ℝ} {s : Params}

def Params.tube (s : Params) (e : ℝ) (χ : ℝ → ℂ) (z : ℝ) :=
  χ (s.time (shearB e) z - Wigner.Opposing.Tube.center (shearB e) (s.q*z))

def Params.scalar (s : Params) (e : ℝ) (j : ℕ) (z : ℝ) : ℂ :=
  tubeWeight e (1/s.R) (s.q*z) (s.time (shearB e) z) s.R j *
  (((4*shearB e*s.q^2*z/s.time (shearB e) z:ℝ):ℂ) *
      ((4:ℂ)*Real.pi*shearB e*frequency (1/s.R) (s.q*z))^(-2:ℤ)) *
  ((s.eta:ℂ)/coeffC (shearB e) (frequency (1/s.R) (s.q*z)) (s.time (shearB e) z))

theorem Shell.scalar_exact (h : Shell δ₀ L s) (hb : Band (shearB e) δ μ)
    (hv : Valid δ s) (j : ℕ) {z : ℝ} (hz : z ∈ times) :
    s.scalar e j z = s.weight e j z * wave (s.lambda*z) := by
  have hc := hv.detuning hb hz
  have hg := reciprocal_exact (σ:=1/s.R) (η:=s.eta) (g:=s.g)
    (zero_lt_one.trans_le hb.base) h.q (times_pos hz) h.eta rfl hc
  change (s.eta:ℂ)/_ = reciprocal (s.args,z) at hg
  rw [Params.scalar, spectator_exact e j (zero_lt_one.trans_le h.R) h.q,
    jacobian_exact h,hg, Params.weight,weight]
  ring

def masked (e : ℝ) (χ : ℝ → ℂ) (n : ℕ) (s : Params) (H : Amp) : Amp :=
  fun z W U => H z W U * s.tube e χ z * wave (-(n:ℝ)*s.theta)

def dressed (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (n : ℕ) (s : Params) (H : Amp) : Amp :=
  fun z W U => masked e χ n s H z W U * s.weight e j z

/-- Physical integrand at a fixed angular parameter and harmonic, with
the low-shell Jacobian and the rescaled input and output energies. -/
def shellKernel (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (n : ℕ) (s : Params) (H : Amp) (U W : ℝ) :=
  (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2,
    masked e χ n s H z W U * s.scalar e j z *
    Complex.exp (Wigner.Opposing.Tube.exponent (shearB e) (frequency (1/s.R) (s.q*z))
      (s.time (shearB e) z) (s.X U) (s.Y W))

theorem Shell.kernel_eq (h : Shell δ₀ L s) (hb : Band (shearB e) δ μ)
    (hv : Valid δ s) (j : ℕ) (χ : ℝ → ℂ) (n : ℕ) (H : Amp) :
    shellKernel e j χ n s H = kernel (shearB e) s (dressed e j χ n s H) := by
  funext U W
  unfold shellKernel kernel
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
  have ht : z ∈ times := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  simp only [h.scalar_exact hb hv j ht,dressed,Complex.exp_add,wave,mul_assoc]

theorem tube_control {f : ι → Params} (h : Band (shearB e) δ μ)
    (hv : ∀ i, Valid δ (f i)) {χ : ℝ → ℂ} (hs : ContDiff ℝ ∞ χ) :
    Control (Icc (1/2:ℝ) 2) (fun i => (f i).tube e χ) := by
  let F := fun p : BandPoint => χ (2*lowRoot (shearB e) p -
    Wigner.Opposing.Tube.center (shearB e) (p.1.1*p.2))
  refine sections (f:=F) (v:=fun i => (f i).freq) isCompact_Icc (disk_compact δ) ?_
    (fun i => (hv i).member)
  intro p hp
  have ht : p.2 ∈ times := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hn := h.domain (show p ∈ disk δ ×ˢ times from ⟨hp.1,ht⟩)
  have hr := (lowRoot_smooth (shearB e)).contDiffAt
    ((normalizedDomain_open _).mem_nhds hn)
  have hb := h.base
  have hd : ContDiffAt ℝ ∞
      (fun x : BandPoint => 1+shearB e*(x.1.1*x.2)^2) p := by fun_prop
  have hm := hd.sqrt (show 1+shearB e*(p.1.1*p.2)^2 ≠ 0 by positivity)
  have hf := ((contDiffAt_const (c:=(2:ℝ))).mul hr).sub
    ((contDiffAt_const (c:=(2:ℝ))).mul hm)
  exact hs.contDiffAt.comp p hf

end Flandrin.OpposingTemporal.Stationary.Low
