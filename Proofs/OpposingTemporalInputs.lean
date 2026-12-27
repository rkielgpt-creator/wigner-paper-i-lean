module
public import OpposingTemporalCompose

@[expose] public section

/-!
Derive the graph bounds from derivatives of the original coefficient
functions a, c and φ. In the scaled regime the mixed derivative is taken
after division by ρ², so the same derivative constant works at small ρ.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

structure Coefficients (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ B z t w : ℝ) : Prop where
  energy : |w| ≤ B
  base : Envelope B (z,w) (fun p => α p.1)
  slope : Envelope B (z,w) (fun p => deriv α p.1)
  other : Envelope B (z,w) (fun p => deriv γ p.1)
  curvatureA : Envelope B (z,w) (fun p => deriv (deriv α) p.1)
  curvatureC : Envelope B (z,w) (fun p => deriv (deriv γ) p.1)
  firstU : Envelope B (t,w) (Function.uncurry (Stationary.du φ))
  duu : Envelope B (t,w) (Function.uncurry (Stationary.du (Stationary.du φ)))
  duw : Envelope B (t,w) (fun p => Stationary.du (dw φ) p.1 p.2 / ρ^2)

def energyCost (μ B : ℝ) := 4*(1+4*(4*B*1)*B)*reciprocalCost μ B
def curvatureCost (μ B : ℝ) := 4*B*energyCost μ B+4*(4*B*1)*B
def coefficientCost (μ B : ℝ) :=
  max (max B (energyCost μ B))
    (max (curvatureCost μ B) (B+composeCost B (energyCost μ B)))

variable {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {μ ρ B z w : ℝ}

theorem coefficientCost.nonneg (μ : ℝ) (hB : 1 ≤ B) : 0 ≤ coefficientCost μ B :=
  ((zero_le_one.trans hB).trans (le_max_left _ _)).trans (le_max_left _ _)

theorem Coefficients.graph (h : Model μ ρ α γ φ) (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (hB : 1 ≤ B) (hc : Coefficients α γ φ ρ B z (energyCoord α γ ρ z w) w) :
    graphBounds α γ φ ρ (coefficientCost μ B) z w := by
  let p : Plane := (z,w)
  let e := Function.uncurry (energyCoord α γ ρ)
  have h₁ := Envelope.const p (a:=1) (A:=1) (by simp)
  have h₂ := Envelope.const p (a:=ρ^2) (A:=1)
    (by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hρ.le hr)
  have h₃ : Envelope B p Prod.snd := Envelope.snd hB hc.energy
  have h₄ := hc.slope.inv h.pos (h.slopeA z) (fun q => h.nz q.1)
  have hu : Envelope (energyCost μ B) p e := by
    have hs := (h₁.add (((hc.other.mul h₂).mul h₃).neg)).mul h₄
    have he : e = ((fun _ => (1:ℝ)) +
        (-(((fun q : Plane => deriv γ q.1)*(fun _ => ρ^2))*Prod.snd))) *
          (fun q : Plane => deriv α q.1)⁻¹ := by
      funext q
      simp [e,Function.uncurry,energyCoord,div_eq_mul_inv,sub_eq_add_neg]
    rw [he]
    exact hs
  have hd : Envelope (curvatureCost μ B) p (Function.uncurry (atD α γ ρ)) :=
    (hc.curvatureA.mul hu).add ((hc.curvatureC.mul h₂).mul h₃)
  have hm : Envelope B (liftGraph e p) (Function.uncurry (du φ)) := hc.firstU
  have hn : Envelope B (liftGraph e p) (Function.uncurry (du (du φ))) := hc.duu
  have hh : Envelope B (liftGraph e p) (fun q => du (dw φ) q.1 q.2 / ρ^2) := hc.duw
  have hp : Envelope (B+composeCost B (energyCost μ B)) p
      (Function.uncurry (reduced α γ φ ρ)) := hc.base.neg.add (hm.compose hu)
  have he : Envelope (composeCost B (energyCost μ B)) p (Function.uncurry (atE α γ φ ρ)) :=
    hn.compose hu
  have ht : Envelope (composeCost B (energyCost μ B)) p (Function.uncurry (atH α γ φ ρ)) :=
    hh.compose hu
  have hk : B ≤ coefficientCost μ B := (le_max_left _ _).trans (le_max_left _ _)
  have hl : energyCost μ B ≤ coefficientCost μ B := (le_max_right _ _).trans (le_max_left _ _)
  have hi : curvatureCost μ B ≤ coefficientCost μ B := (le_max_left _ _).trans (le_max_right _ _)
  have hj : B+composeCost B (energyCost μ B) ≤ coefficientCost μ B :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hg := (le_add_of_nonneg_left (zero_le_one.trans hB)).trans hj
  exact ⟨(hp.increase hj).bounds,(hu.increase hl).bounds,
    Envelope.bounds (f:=atA α) (p:=p) (hc.slope.increase hk),
    Envelope.bounds (f:=atA γ) (p:=p) (hc.other.increase hk),
    (hd.increase hi).bounds,(he.increase hg).bounds,(ht.increase hg).bounds⟩

end Flandrin.OpposingTemporal.Stationary
