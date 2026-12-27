module
public import WignerEndpointProperRegionDot
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-!
# A single cutoff for the negative basis and displaced packets

Choose the separation only after the support S has been fixed. The
smaller window around each test center and every point of S lies where
the cutoff equals one. The positive center and its midpoints with S
remain inside a compact interval to the right of the endpoint.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Set Metric
open scoped SchwartzMap

variable {S : Set ℝ} {a L η : ℝ}

theorem endpoint_margin (hL : 0 < L) (hS : IsCompact S)
    (hSI : S ⊆ Ioo (a-L) (a+L)) :
    ∃ η : ℝ, 0 < η ∧ η < L/10 ∧ ∀ y ∈ S, |y-a| ≤ L-4*η := by
  have hT : IsCompact (insert a S) := hS.insert a
  obtain ⟨y,hy,hm⟩ := hT.exists_isMaxOn (insert_nonempty _ _)
    (show Continuous (fun y : ℝ => |y-a|) by fun_prop).continuousOn
  have hy' : |y-a| < L := by
    rcases mem_insert_iff.mp hy with rfl | hy
    · simpa using hL
    · obtain ⟨hl,hr⟩ := hSI hy
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨(L-|y-a|)/12,by linarith,by linarith [abs_nonneg (y-a)],?_⟩
  intro z hz
  have h : |z-a| ≤ |y-a| := hm (mem_insert_of_mem a hz)
  linarith

theorem endpoint_cutoff (hη : 0 < η) (hL : η < L/10) (a : ℝ) :
    ∃ χ : EndpointTestsDot (Ioo (a-L) (a+L)),
      (∀ t, |t-a| ≤ L-η/2 → χ.val t = 1) ∧ ∀ t, ‖χ.val t‖ ≤ 1 := by
  let b : ContDiffBump a := ⟨L-η/2,L-η/4,by linarith,by linarith⟩
  let χ : 𝓢(ℝ,ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hc : χ ∈ endpointSupportedSchwartzDot (Ioo (a-L) (a+L)) := by
    refine ⟨closedBall a b.rOut,isCompact_closedBall _ _,?_,?_⟩
    · intro t ht
      have h : |t-a| ≤ L-η/4 := by rwa [mem_closedBall, Real.dist_eq] at ht
      obtain ⟨hl,hr⟩ := abs_le.mp h
      exact ⟨by linarith,by linarith⟩
    · intro t ht
      change (b t : ℂ) = 0
      rw [b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr ht)),Complex.ofReal_zero]
  refine ⟨⟨χ,hc⟩,?_,?_⟩
  · intro t ht
    change (b t : ℂ) = 1
    rw [b.one_of_mem_closedBall (mem_closedBall.mpr (by rwa [Real.dist_eq])),Complex.ofReal_one]
  · intro t
    change ‖(b t : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg b.nonneg]
    exact b.le_one

theorem endpoint_window_geometry (hη : 0 < η) (hL : η < L/10)
    (hS : ∀ y ∈ S, |y-a| ≤ L-4*η)
    (χ : 𝓢(ℝ,ℂ)) (hχ : ∀ t, |t-a| ≤ L-η/2 → χ t = 1) :
    (∀ y ∈ S, ∀ t, |t-y| < η/4 → χ t = 1) ∧
    ∀ x, |x-a| ≤ η/4 →
      (∀ t, |t-(x+(L-η))| < η/4 → χ t = 1) ∧
      (∀ t, |t-(x-(L-η))| < η/4 → χ t = 1) ∧
      x+(L-η) ∈ Icc (a+η) (a+L) ∧
      ∀ y ∈ S, ((x+(L-η))+y)/2 ∈ Icc (a+η) (a+L) := by
  constructor
  · intro y hy t ht
    obtain ⟨hl,hr⟩ := abs_le.mp (hS y hy)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
    apply hχ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro x hx
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    refine ⟨?_,?_,⟨by linarith,by linarith⟩,?_⟩
    · intro t ht
      obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
      apply hχ
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro t ht
      obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
      apply hχ
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro y hy
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hS y hy)
      exact ⟨by linarith,by linarith⟩

#print axioms endpoint_margin
#print axioms endpoint_cutoff
#print axioms endpoint_window_geometry
end Wigner.NegativeCorrection
