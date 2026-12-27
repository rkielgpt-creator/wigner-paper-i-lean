module
public import SupplementGraphIdentity
public import CompareSingle

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open NormedSpace
open scoped Matrix Matrix.Norms.Operator

def chartLift (S : Mat d) := physical (cayleyChart S)

theorem chart_one (d : ℕ) : chartLift (1 : Mat d) = LinearIsometryEquiv.refl ℂ _ := by
  simp [chartLift,cayleyChart,physical_zero]

theorem chart_velocity (hd : 0 < d) {S : ℝ → Mat d} {X : Mat d} {t : ℝ}
    (hS : HasDerivAt S (S t * X) t)
    (hs : ∀ u, S u ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hi : IsUnit (S t + 1).det) :
    BodyAt hd (fun u => chartLift (S u)) (S t) (lieQuadratic X) t := by
  have h := lineBody hd
  obtain ⟨D,hD,hx⟩ := chart_body hS (hs t) hi
  have hh : ∀ᶠ u in 𝓝 t, (cayleyChart (S u)).IsSymm := by
    have ht : ∀ᶠ u in 𝓝 t, IsUnit (S u+1) :=
      (hS.add_const 1).continuousAt.eventually (Units.isOpen.eventually_mem
        ((Matrix.isUnit_iff_isUnit_det _).mpr hi))
    exact ht.mono fun u hu => cayleyChart_symmetric ((Matrix.isUnit_iff_isUnit_det _).mp hu) (hs u)
  have he : D.IsSymm := by
    have hh' := (transpose_deriv hD).congr_of_eventuallyEq
      (show (fun u => cayleyChart (S u)) =ᶠ[𝓝 t] (fun u => (cayleyChart (S u))ᵀ) from
        hh.mono fun _ hp => hp.eq.symm)
    exact hh'.unique hD
  have hc := (physical_calibrated (cayleyChart_symmetric hi (hs t)) (cayleyChart_regular hi)).cov
  rw [cayleyChart_right hi] at hc
  refine ⟨h.strong hD.continuousAt hh (cayleyChart_regular hi),hs t,hc,?_,?_⟩
  · rw [←hx]
    exact body_symm he _
  · intro v
    have hv := h.curve hD hh (cayleyChart_regular hi) v
    rw [hx] at hv
    exact hv

theorem quotient_velocity {hd : 0 < d} {U V : ℝ → Lift d} {A B X : Mat d} {t : ℝ}
    (hu : BodyAt hd U A X t) (hv : BodyAt hd V B X t) (x : FockH d) :
    HasDerivAt (fun s => U s ((V s).symm (embed hd x))) 0 t := by
  obtain ⟨y,hy,_⟩ := hv.inverse.deriv x
  have hz := congrArg (V t) hy
  rw [LinearIsometryEquiv.apply_symm_apply] at hz
  have hg := hv.strong.inverse (hv.deriv y)
  rw [←hz,map_smul,LinearIsometryEquiv.symm_apply_apply] at hg
  have hh := hu.strong.product hg (w := I • U t (symbol hd X y)) (by rw [hy]; exact hu.deriv y)
  rw [map_neg,map_smul,neg_add_cancel] at hh
  exact hh

#print axioms quotient_velocity
end Flandrin.Graph
