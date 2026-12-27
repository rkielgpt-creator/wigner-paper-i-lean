module
public import OpposingLowPanel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {f : ι → Params}

def radial (p : Plane) := Real.sqrt (p.1*p.2)

theorem Panel.radial_bounds (h : Panel a b c d r) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (ι : Type) (u : ι → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i, |u i| ≤ M) →
      SmallField a b c d r (fun i t w => u i*Real.sqrt (t*w)) (M*T) := by
  have hs : ∀ x ∈ largePanel a b c d r, ContDiffAt ℝ ∞ radial x := by
    intro x hx
    have hu := h.positive hx
    exact (contDiffAt_fst.mul contDiffAt_snd).sqrt (mul_pos hu.1 hu.2).ne'
  have hc (ι : Type) : Control (fieldBox a b c d r) (fun _ : ι => radial) :=
    (compact_control ι (isCompact_Icc.prod isCompact_Icc) hs).mono fieldBox.closed
  obtain ⟨T,hT,ht⟩ := (hc Unit).up 2
  refine ⟨T,hT,?_⟩
  intro ι u M hM hu
  have he : ∀ i, ‖u i‖ ≤ M := fun i => by rw [Real.norm_eq_abs]; exact hu i
  refine ⟨(Control.const _ hM he).mul (hc ι),?_⟩
  intro i n hn x hx
  change ‖iteratedFDeriv ℝ n (u i • radial) x‖ ≤ M*T
  rw [iteratedFDeriv_const_smul_apply ((hs x (fieldBox.closed hx)).of_le (by simp)),norm_smul]
  exact mul_le_mul (he i) (ht n hn () x hx) (norm_nonneg _) hM

theorem Chart.rough (h : Chart β a b c d r δ μ A) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ ∧
      ∀ (ι : Type) (f : ι → Params), (∀ i, Valid δ₀ (f i)) →
      Data h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β)
        (fun i => (f i).gammaZ β) (fun i => (f i).field) (h.setup.threshold (A+1)) (A+1) := by
  obtain ⟨T,hT,ht⟩ := h.panel.radial_bounds
  have hn : 0 ≤ A+1 := by linarith [h.setup.one]
  let ε := h.setup.threshold (A+1)
  have he : 0 < ε := h.setup.threshold_pos hn
  refine ⟨min δ (ε/T),lt_min h.band.radius (by positivity),min_le_left _ _,?_⟩
  intro ι f hv
  have hc := fun i => (hv i).mono (min_le_left _ _)
  refine (h.time_data hc).rough hn (h.curvature hc) ?_
  have hf := ht ι (fun i => (f i).angular) (ε/T) (by positivity)
    (fun i => (hv i).angle.trans (min_le_right _ _))
  rw [div_mul_cancel₀ ε (by positivity : T ≠ 0)] at hf
  exact hf

def Tiny (K r : ℝ) (s : Params) := s.rho ≤ r ∧ |s.detune| ≤ K*s.rho

theorem Tiny.normalized {s : Params} (h : Tiny K r s) (hv : Valid δ s) :
    |s.angular / s.rho^2| ≤ K := by
  have hp := hv.radial
  rw [abs_div,abs_of_nonneg (sq_nonneg s.rho),Params.angular,abs_mul,abs_mul,abs_of_pos hp]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hp.le)
    (abs_cos_le_one _)).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.2 hp.le

theorem Chart.tiny (h : Chart β a b c d r δ μ A) (hK : 0 ≤ K) :
    ∃ δ₀ r₀ T, 0 < δ₀ ∧ δ₀ ≤ δ ∧ 0 < r₀ ∧ 0 ≤ T ∧
      ∀ (ι : Type) (f : ι → Params), (∀ i, Valid δ₀ (f i)) → (∀ i, Tiny K r₀ (f i)) →
      Data h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β)
        (fun i => (f i).gammaZ β) (fun i => (f i).field) T (h.setup.threshold T) ∧
      Scaled h.setup (fun i => (f i).rho) (fun i => (f i).field) (h.setup.threshold T) T := by
  obtain ⟨B,hB,hb⟩ := h.panel.radial_bounds
  let T := K*B
  have hT : 0 ≤ T := by unfold T; positivity
  let E := h.setup.threshold T
  have hE : 0 < E := h.setup.threshold_pos hT
  obtain ⟨d₀,h₀,hc⟩ := curvature_tube (zero_lt_one.trans_le h.band.base) (half_pos hE)
  refine ⟨min δ d₀,E/2,T,lt_min h.band.radius h₀,min_le_left _ _,half_pos hE,hT,?_⟩
  intro ι f hv ht
  have hu := h.time_data (fun i => (hv i).mono (min_le_left _ _))
  have hf : SmallField a b c d r
      (Local.normalize (fun i => (f i).rho) (fun i => (f i).field)) T := by
    have he : Local.normalize (fun i => (f i).rho) (fun i => (f i).field) =
        fun i U W => ((f i).angular/(f i).rho^2)*Real.sqrt (U*W) := by
      funext i U W
      unfold Local.normalize Params.field
      ring
    rw [he]
    exact hb ι _ K hK (fun i => (ht i).normalized (hv i))
  refine ⟨hu.scaled hT ?_ hf,hu.scale hT hf⟩
  intro i z hz
  have hd := (hv i).mono (min_le_right _ _)
  have hx := hc _ hd.member _ (h.panel.inside hz)
  have hr : (f i).rho^2 ≤ E/2 :=
    (sq_le (hv i).radial.le (hv i).small).trans (ht i).1
  exact (add_le_add hx.le hr).trans_eq (add_halves E)

end Flandrin.OpposingTemporal.Stationary.Low
