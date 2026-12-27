module
public import OpposingLowPhysicalG

@[expose] public section

/-! # Literal physical joint amplitude on both nonresonant tails

Reuse the author's actual source, normalized scalar, both Jacobians,
positive Gaussian and ChartMask. The ratio q/eta can diverge on the
small-detuning tail; it occurs only in the author's *resonant change of
variables*, not in source. Replace only the two unused ratio coordinates
by zero in a compact auxiliary chart. The physical source is unchanged
definitionally and the same exact scalar/positive-branch proofs apply.
No condition q <= K*eta is imposed. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval Topology

variable {ι : Type} {e β a b c d r δ μ δ₀ L : ℝ}

def nonresParsDot (s : Params) : Inputs :=
  ((s.scales,s.eta),(0:Plane),((1/s.R)/s.q,(1/s.R)/s.eta),s.trig)

def nonresArenaDot (δ₀ : ℝ) : Set Inputs :=
  ((Icc 0 δ₀ ×ˢ Icc 0 1) ×ˢ Icc 0 δ₀) ×ˢ
    ({0} ×ˢ ((Icc 0 1 ×ˢ Icc 0 (1/8)) ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)))

theorem nonresArena_compact_dot (δ₀ : ℝ) : IsCompact (nonresArenaDot δ₀) :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod
    (isCompact_singleton.prod ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)))

/-- The compact chart is an exact relabelling for the untransformed
source, not a new approximation of the physical weight. -/
theorem source_nonresPars_eq_dot (e : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    (H : VAmplitude) (s : Params) (x : VPoint) :
    source e j χ H (Pars s,x) = source e j χ H (nonresParsDot s,x) := rfl

theorem nonresPars_mem_dot {s : Params} (hb : Band β δ μ)
    (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*β)) (h : Shell δ₀ L s) :
    nonresParsDot s ∈ nonresArenaDot δ₀ := by
  have ha := h.arg_mem hb hd hs
  exact ⟨⟨⟨⟨h.q.le,h.upper⟩,⟨h.rho.le,h.rho_le⟩⟩,h.eta.le,h.small⟩,
    mem_singleton _,⟨ha.2.1,ha.2.2.1⟩,s.angles⟩

/-- Same exact physical weightArg and polarArg validity, with no
ratio q/eta boundedness assumption and no resonant reachability. -/
theorem nonresArgs_dot {u : Inputs} {p : Physical} {g : ℝ}
    (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*shearB e))
    (hu : u∈nonresArenaDot δ₀) (hP : p∈basicBox a b c d) (hg : g∈gBand) :
    weightArg (u,p,g)∈weightSet (shearB e) δ ×ˢ Icc (1/2:ℝ) 2 ∧
      polarBase (polarArg (u,p,g))∈lowResidualDomain (shearB e) := by
  have h₀ := hu.1.1.1
  have h₁ := hu.1.2
  have hq : u.1.1.1≤δ := by linarith [h₀.2,hd,hb.radius]
  have ht : |u.1.2*g|≤δ := by
    rw [abs_mul,abs_of_nonneg h₁.1,mul_comm]
    exact (mul_le_mul hg.2 h₁.2 h₁.1 (by norm_num)).trans hd
  have hz := hp.box hP
  have hD := disk_mem h₀.1 hq ht
  exact ⟨⟨⟨⟨hD,⟨h₀.1,h₀.2.trans hs⟩,mem_univ _⟩,hu.2.2.1.1,
    hu.2.2.1.2,hg⟩,hP.2.1⟩,hb.domain ⟨hD,hz.2.1⟩⟩

theorem nonres_source_smooth_dot
    (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*shearB e))
    (j : ℕ) {χ : ℝ → ℂ} {H : VAmplitude}
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    {x : Coordinates} (hu : x.1∈nonresArenaDot δ₀) :
    ContDiffAt ℝ ∞ (source e j χ H) x := by
  have hc : IsClosed (basicBox a b c d) :=
    isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  by_cases hx : x.2∈basicBox a b c d ×ˢ gBand
  · obtain ⟨hxP,hg⟩ := hx
    obtain ⟨hw,hr⟩ := nonresArgs_dot hp hb hd hs hu hxP hg
    have ht : ContDiffAt ℝ ∞ weightArg x := by unfold weightArg; fun_prop
    have hp' : ContDiffAt ℝ ∞ polarArg x := by unfold polarArg; fun_prop
    have hU : 0<(polarArg x).2.2.2 :=
      (hp.margin.trans hp.right).trans_le hxP.2.2.1
    have hW : 0<(polarArg x).2.1 :=
      (hp.margin.trans hp.left).trans_le hxP.1.1
    have hf := polar_smooth (zero_lt_one.trans_le hb.base) hr hU hW
    have htime := (weight_time_smooth hb hw).1.comp x ht
    have hroot : ContDiffAt ℝ ∞
        (fun y : Coordinates => 1+shearB e*(y.1.1.1.1*y.2.1.2.1)^2) x := by fun_prop
    have hbpos : 0 < shearB e := zero_lt_one.trans_le hb.base
    have hm := hroot.sqrt (show 1+shearB e*(x.1.1.1.1*x.2.1.2.1)^2≠0 by positivity)
    have ha : ContDiffAt ℝ ∞ (tubeAt e χ) x :=
      hχ.contDiffAt.comp x (htime.sub ((contDiffAt_const (c:=(2:ℝ))).mul hm))
    exact (((hh.smooth.contDiffAt.comp x contDiffAt_snd).mul ha).mul
      ((weight_smooth hb hw j).comp x ht)).mul (hf.comp x hp')
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    have hn : ∀ᶠ y : Coordinates in 𝓝 x, y.2∉basicBox a b c d ×ˢ gBand :=
      continuous_snd.continuousAt ((hc.prod gBand_closed).isOpen_compl.mem_nhds hx)
    filter_upwards [hn] with y hy
    apply source_zero
    by_cases hyP : y.2.1∈basicBox a b c d
    · exact hh.band _ _ (fun hg => hy ⟨hyP,hg⟩)
    · exact hh.outside hyP _

/-- The actual full damped amplitude, with all mixed z,U,W,g jets
uniform before the shell index. This is the needed input to the
parametric nonstationary recurrence. -/
theorem nonres_source_control_dot
    (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*shearB e))
    {f : ι → Params} (hv : ∀ i, Shell δ₀ L (f i))
    (j : ℕ) {χ : ℝ → ℂ} {H : VAmplitude}
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H) :
    (∀ i, ContDiff ℝ ∞ (fun x : VPoint => source e j χ H (Pars (f i),x))) ∧
      Control (basicBox a b c d ×ˢ gBand)
        (fun i x => source e j χ H (Pars (f i),x)) := by
  have ha (i : ι) := nonresPars_mem_dot hb hd hs (hv i)
  have he (i : ι) : (fun x : VPoint => source e j χ H (Pars (f i),x)) =
      fun x => source e j χ H (nonresParsDot (f i),x) :=
    funext (source_nonresPars_eq_dot e j χ H (f i))
  have hG : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx => abs_le.mp hx.2)
  have hB : IsCompact (basicBox a b c d ×ˢ gBand) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod hG
  constructor
  · intro i
    rw [he i]
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (nonres_source_smooth_dot hp hb hd hs j hχ hh (x:=(nonresParsDot (f i),x))
      (ha i)).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  · have hC := sections (S:=basicBox a b c d ×ˢ gBand)
      (K:=nonresArenaDot δ₀) hB (nonresArena_compact_dot δ₀)
      (f:=source e j χ H)
      (fun _ hx => nonres_source_smooth_dot hp hb hd hs j hχ hh hx.1) ha
    have hEq : (fun i x => source e j χ H (nonresParsDot (f i),x)) =
        (fun i x => source e j χ H (Pars (f i),x)) := by
      funext i x
      exact (source_nonresPars_eq_dot e j χ H (f i) x).symm
    rw [hEq] at hC
    exact hC

/-- Exact physical g integrand identity on either nonresonant tail,
without assuming the resonant Scene condition. The harmonic factor
is untouched, and the scalar and Gaussian are included exactly once. -/
theorem nonres_exact_g_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (j n : ℕ)
    {χ : ℝ → ℂ} {H : VAmplitude} (hh : ChartMask a b c d H)
    {s : Params} (hS : Shell δ₀ L s) (p : Physical) (g : ℝ) :
    atPhysicalG e j χ H n s p g =
      wave (-(n:ℝ)*s.theta)*atG e j χ H s p g := by
  by_cases hz : H (p,g)=0
  · change H (p,g)*_*_*_*_ = _*(H (p,g)*_*_*_*_)
    simp only [hz,zero_mul,mul_zero]
  have hg : g∈gBand := by by_contra hn; exact hz (hh.band _ _ hn)
  have hp' : p∈basicBox a b c d := by by_contra hn; exact hz (hh.outside hn _)
  have hu : 0≤p.2.2 := ((hp.margin.trans hp.right).trans_le hp'.2.2.1).le
  have hw : 0≤p.1 := ((hp.margin.trans hp.left).trans_le hp'.1.1).le
  have ht := (hp.box hp').2.1
  have hg' := hS.within hg
  have hδ : δ₀≤1 := by linarith [hd,hb.small]
  have hv := (hg'.valid hδ).mono hd
  have he := hv.exponential hb ht hu hw
  rw [Complex.exp_add,hv.phase_in_time (p:=p) hb ht hu hw] at he
  change wave (s.lambda*p.2.1) *
    Complex.exp (Wigner.Opposing.Tube.exponent (shearB e) (frequency (1/s.R) (s.q*p.2.1))
      ((withG s g).time (shearB e) p.2.1) (s.X p.2.2) (s.Y p.1)) =
    polarGaussian (shearB e) (polarArg (Pars s,p,g)) * wave (realPhase (shearB e) s p g) at he
  rw [atPhysicalG,hg'.scalar_exact hb hv j ht]
  change H (p,g) * tubeAt e χ (Pars s,p,g) * wave (-(n:ℝ)*s.theta) *
    (weight e j (weightArg (Pars s,p,g))*wave (s.lambda*p.2.1)) * _ =
      wave (-(n:ℝ)*s.theta) * (H (p,g) * tubeAt e χ (Pars s,p,g) *
        weight e j (weightArg (Pars s,p,g)) * polarGaussian (shearB e) (polarArg (Pars s,p,g)) *
        wave (realPhase (shearB e) s p g))
  rw [mul_assoc _ (polarGaussian _ _),← he]
  ring

#print axioms nonresArena_compact_dot
#print axioms source_nonresPars_eq_dot
#print axioms nonresPars_mem_dot
#print axioms nonresArgs_dot
#print axioms nonres_source_smooth_dot
#print axioms nonres_source_control_dot
#print axioms nonres_exact_g_dot
end Flandrin.OpposingTemporal.Stationary.Low
