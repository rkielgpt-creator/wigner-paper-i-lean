module
public import OpposingLowBand

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

structure Panel (a b c d r : ℝ) : Prop where
  input : a ≤ b
  output : c ≤ d
  margin : 0 < r
  left : r < a
  right : r < c
  size : r ≤ 1/4

theorem panel_exists (hw : 0 < a) (hu : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ r, Panel a b c d r := by
  let r := min (1/4:ℝ) (min (a/2) (c/2))
  exact ⟨r,hab,hcd,lt_min (by norm_num) (lt_min (half_pos hw) (half_pos hu)),
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hw),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hu),min_le_left _ _⟩

theorem Panel.inside (h : Panel a b c d r) : collar (1/2) 2 r ⊆ times :=
  fun _ hz => ⟨by linarith [h.size,hz.1],by linarith [h.size,hz.2]⟩

def largePanel (a b c d r : ℝ) := Icc (c-r) (d+r) ×ˢ Icc (a-r) (b+r)
def basicBox (a b c d : ℝ) := regionBox a b c d (1/2) 2

theorem Panel.positive (h : Panel a b c d r) {x : Plane} (hx : x ∈ largePanel a b c d r) :
    0 < x.1 ∧ 0 < x.2 :=
  ⟨(sub_pos.mpr h.right).trans_le hx.1.1,(sub_pos.mpr h.left).trans_le hx.2.1⟩

/-- The coordinate g is signed. The chart uses γ = ηg and keeps both
angular parameters through sin θ and cos θ. -/
structure Params where
  R : ℝ
  q : ℝ
  eta : ℝ
  g : ℝ
  rho : ℝ
  theta : ℝ

namespace Params

def detune (s : Params) := s.eta*s.g
def freq (s : Params) : Plane := (s.q,s.detune)
def lambda (s : Params) := s.R*s.q
def kappa (s : Params) := s.lambda*s.eta*s.rho
def M (s : Params) := s.lambda*s.rho^2
def alphaZ (s : Params) (β : ℝ) := timeA β s.freq
def gammaZ (s : Params) (β : ℝ) := timeC β s.freq
def point (s : Params) (z : ℝ) : LowResidualPoint := ((1/s.R)/s.q,s.freq,z)
def angular (s : Params) := s.detune*s.rho*Real.cos s.theta
def field (s : Params) (U W : ℝ) := s.angular*Real.sqrt (U*W)
def phase (s : Params) (β z W U : ℝ) := z - s.alphaZ β z*U -
  s.gammaZ β z*s.rho^2*W + s.detune*s.rho*Real.sqrt (U*W)*Real.cos s.theta

theorem phase_eq (s : Params) (β : ℝ) :
    s.phase β = temporalPhase (s.alphaZ β) (s.gammaZ β) s.field s.rho := by
  funext z W U
  unfold phase field temporalPhase angular
  ring

end Params

structure Valid (δ : ℝ) (s : Params) : Prop where
  radius : 1 ≤ s.R
  lower : 1/s.R ≤ s.q
  upper : s.q ≤ δ
  size : |s.detune| ≤ δ
  radial : 0 < s.rho
  small : s.rho ≤ 1

variable {s : Params}

theorem Valid.qpos (h : Valid δ s) : 0 < s.q :=
  (one_div_pos.mpr (zero_lt_one.trans_le h.radius)).trans_le h.lower

theorem Valid.member (h : Valid δ s) : s.freq ∈ disk δ :=
  disk_mem h.qpos.le h.upper h.size

theorem Valid.mono (h : Valid δ s) {δ' : ℝ} (he : δ ≤ δ') : Valid δ' s :=
  ⟨h.radius,h.lower,h.upper.trans he,h.size.trans he,h.radial,h.small⟩

theorem Valid.lambda (h : Valid δ s) : 1 ≤ s.lambda := by
  rw [Params.lambda,mul_comm]
  exact (div_le_iff₀ (zero_lt_one.trans_le h.radius)).mp h.lower

theorem Valid.angle (h : Valid δ s) : |s.angular| ≤ δ := by
  rw [Params.angular,abs_mul,abs_mul,abs_of_pos h.radial]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) h.radial.le)
    (abs_cos_le_one _)).trans ((mul_le_of_le_one_right (abs_nonneg _) h.small).trans h.size)

theorem Valid.jet_point (h : Valid δ s) {z : ℝ} (hz : z ∈ times) :
    s.point z ∈ Icc (0:ℝ) 1 ×ˢ (disk δ ×ˢ times) :=
  ⟨⟨div_nonneg (one_div_pos.mpr (zero_lt_one.trans_le h.radius)).le h.qpos.le,
    (div_le_one h.qpos).mpr h.lower⟩,h.member,hz⟩

structure Chart (β a b c d r δ μ A : ℝ) : Prop where
  panel : Panel a b c d r
  band : Band β δ μ
  setup : Setup a b c d (1/2) 2 r μ A
  data : TimeData setup (fun _ : ↥(disk δ) => 1)
    (fun p => timeA β p) (fun p => timeC β p)
  curve : Curve (1/2) 2 r (fun _ : ↥(disk δ) => 1)
    (fun p => timeA β p) (A+1)

theorem chart_exists (h : Panel a b c d r) (hb : 1 ≤ β) :
    ∃ δ μ A, Chart β a b c d r δ μ A := by
  obtain ⟨δ,μ,hb⟩ := band_exists hb
  obtain ⟨A,q,hd,hc⟩ := time_bounds h.input h.output (show (1/2:ℝ) ≤ 2 by norm_num)
    h.margin hb.lower (hb.alpha.mono h.inside) (hb.gammaC.mono h.inside)
    (ρ:=fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
    (fun p _ hz => (hb.slopes_actual p.property (h.inside hz)).1)
    (fun p _ hz => (hb.slopes_actual p.property (h.inside hz)).2)
  exact ⟨δ,μ,A,h,hb,q,hd,hc⟩

variable {f : ι → Params}

theorem Chart.time_data (h : Chart β a b c d r δ μ A) (hv : ∀ i, Valid δ (f i)) :
    TimeData h.setup (fun i => (f i).rho) (fun i => (f i).alphaZ β) (fun i => (f i).gammaZ β) := by
  let g := fun i => (⟨(f i).freq,(hv i).member⟩ : ↥(disk δ))
  exact ⟨h.data.alpha.pre g,h.data.gamma.pre g,fun i => (hv i).radial,fun i => (hv i).small,
    fun i => h.data.slopeA (g i),fun i => h.data.slopeC (g i),fun i => h.data.valueA (g i),
    fun i => h.data.boundC (g i),fun i => h.data.curveC (g i)⟩

theorem Chart.curvature (h : Chart β a b c d r δ μ A) (hv : ∀ i, Valid δ (f i)) :
    Curve (1/2) 2 r (fun i => (f i).rho) (fun i => (f i).alphaZ β) (A+1) := by
  intro i z hz
  have hb := h.curve ⟨(f i).freq,(hv i).member⟩ z hz
  exact (add_le_add le_rfl (pow_le_pow_left₀ (hv i).radial.le (hv i).small 2)).trans hb

end Flandrin.OpposingTemporal.Stationary.Low
