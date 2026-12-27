module
public import ChordUniform
public import ChordMomentJoint

@[expose] public section

/-!
# Constancy of annular degree during linear interpolation
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex 94-97 (blob 24243d13). Extend the interpolation parameter
to a complex ball to apply joint holomorphy with constant weight.
-/
open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

lemma count_constant {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 2))
    (hi : ∀ t ∈ ball (0 : ℂ) 2, ∃ n : ℕ, g t = n)
    (h0 : g 0 = 2) : g 1 = 2 := by
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by norm_num
  obtain ⟨n,hn⟩ := hi 1 h1
  have h := (convex_ball (0 : ℂ) (2 : ℝ)).isPreconnected
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have ha : ContinuousOn (fun t => (g t).re) (ball 0 2) :=
    Complex.continuous_re.comp_continuousOn hg
  have mid (a : ℝ) (hm : a ∈ (fun t => (g t).re) '' ball (0 : ℂ) 2) :
      ∃ k : ℕ, (k : ℝ) = a := by
    obtain ⟨t,ht,rfl⟩ := hm
    obtain ⟨k,hk⟩ := hi t ht
    exact ⟨k, by simp [hk]⟩
  rcases lt_trichotomy n 2 with hl|he|hu
  · have hle : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    obtain ⟨k,hk⟩ := mid (3/2) (h.intermediate_value h1 hz ha
      (by simp only [mem_Icc,hn,h0,Complex.natCast_re,Complex.re_ofNat]; constructor <;> linarith))
    have : 2*k = 3 := by exact_mod_cast (show 2*(k:ℝ) = 3 by linarith)
    omega
  · simp [hn,he]
  · have hle : 3 ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    obtain ⟨k,hk⟩ := mid (5/2) (h.intermediate_value hz h1 ha
      (by simp only [mem_Icc,hn,h0,Complex.natCast_re,Complex.re_ofNat]; constructor <;> linarith))
    have : 2*k = 5 := by exact_mod_cast (show 2*(k:ℝ) = 5 by linarith)
    omega

lemma disk_count {r R : ℝ} {x u v : ℂ} (hr : 0 < r)
    (hp : u*v = 1) (hs : u+v = 2*x)
    (hu : r < ‖u‖ ∧ ‖u‖ < R) (hv : r < ‖v‖ ∧ ‖v‖ < R) :
    annulusMoment r R diskX (fun _ => 1) 1 x = 2 := by
  have hQ : AnalyticOnNhd ℂ (fun w => (2*w)⁻¹) (ringRegion r R) := by
    intro w hw
    exact (analyticAt_const.mul analyticAt_id).inv (by simp [ring_ne_zero hr hw])
  have he (w : ℂ) (hw : w ∈ rims r R) :
      ∀ᶠ z in 𝓝 w, diskX z - x = (z-u)*(z-v)*(2*z)⁻¹ :=
    (eventually_ne_nhds (ring_ne_zero hr (boundary_ring (hu.1.trans hu.2).le hw))).mono
      fun _ hz => disk_factor hp hs hz
  rw [annulusMoment_of_factor hr hu hv (differentiableOn_const 1) hQ
    (fun w hw => by simp [ring_ne_zero hr hw]) he]
  norm_num

def interpolateX (X : ℂ → ℂ) (t w : ℂ) := diskX w + t * (X w - diskX w)

lemma interpolation_analytic {r R : ℝ} {X : ℂ → ℂ} (hr : 0 < r)
    (hX : AnalyticOnNhd ℂ X (ringRegion r R)) :
    AnalyticOnNhd ℂ (Function.uncurry (interpolateX X)) (ball 0 2 ×ˢ ringRegion r R) := by
  intro p hp
  have hd : AnalyticAt ℂ diskX p.2 :=
    (analyticAt_id.add (analyticAt_id.inv (ring_ne_zero hr hp.2))).div_const
  exact (hd.fun_comp analyticAt_snd).fun_add (analyticAt_fst.fun_mul
    (((hX _ hp.2).fun_sub hd).fun_comp analyticAt_snd))

lemma interpolation_avoids {r R δ : ℝ} {X : ℂ → ℂ} {V : Set ℂ}
    (hδ : 0 < δ) (hc : ∀ w ∈ rims r R, ‖X w - diskX w‖ ≤ δ)
    (gap : ∀ x ∈ V, ∀ w ∈ rims r R, 2 * δ ≤ ‖diskX w - x‖) :
    ∀ t ∈ ball (0:ℂ) 2, ∀ x ∈ V, ∀ w ∈ rims r R, interpolateX X t w - x ≠ 0 := by
  intro t ht x hx w hw he
  have ht' : ‖t‖ < 2 := by simpa using ht
  have hm : ‖t * (X w - diskX w)‖ < 2 * δ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hc w hw) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right ht' hδ)
  have hh : diskX w - x = -(t * (X w - diskX w)) := by
    unfold interpolateX at he
    linear_combination he
  rw [← norm_neg, ← hh] at hm
  exact hm.not_ge (gap x hx w hw)

#print axioms interpolation_avoids
end Wigner.Strip.Chord
