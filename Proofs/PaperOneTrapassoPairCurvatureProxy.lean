module
public import PaperOneTrapassoProxyIntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Actual two-midpoint curvature derivative and affine gap proxy

Smooth convex graph stage of the actual pair estimate in Trapasso
arXiv:2612.40076v1, Lemma 4.7, especially equation (4.5). The phase is the
published γ convention; multiply by λ=2π for the physical kernel.
The gap is an actual measurable set and its integrals are literal.
The cell separation/curvature mass and endpoint remainder bounds
are separate geometric obligations, explicitly exposed.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory
open scoped Interval
attribute [local instance] Classical.propDecidable

def pairOscPhaseDot (γ : ℝ→ℝ) (x z y : ℝ) : ℝ :=
  (x-y)*γ ((x+y)/2)-(z-y)*γ ((z+y)/2)

def tangentHeightDot (γ γ' : ℝ→ℝ) (y a : ℝ) : ℝ :=
  γ a-(a-y)*γ' a

set_option maxHeartbeats 1000000 in
/-- The derivative of the literal pair phase is a difference of
tangent heights. No claim that it is monotone or nonvanishing. -/
theorem pairOscPhase_tangent_derivative_dot (γ γ' : ℝ→ℝ) (x z y : ℝ)
    (hγ : ∀ a, HasDerivAt γ (γ' a) a) :
    HasDerivAt (pairOscPhaseDot γ x z)
      (tangentHeightDot γ γ' y ((z+y)/2)-tangentHeightDot γ γ' y ((x+y)/2)) y := by
  have hId : HasDerivAt (fun t : ℝ => t) 1 y := by
    exact hasDerivAt_id' y
  have hmx : HasDerivAt (fun t:ℝ=>(x+t)/2) (1/2:ℝ) y :=
    (hId.const_add x).div_const 2
  have hmz : HasDerivAt (fun t:ℝ=>(z+t)/2) (1/2:ℝ) y :=
    (hId.const_add z).div_const 2
  have hux : HasDerivAt (fun t:ℝ=>x-t) (-1:ℝ) y := hId.const_sub x
  have huz : HasDerivAt (fun t:ℝ=>z-t) (-1:ℝ) y := hId.const_sub z
  have hpx : HasDerivAt (fun t : ℝ => (x-t)*γ ((x+t)/2))
      ((-1)*γ ((x+y)/2)+(x-y)*(γ' ((x+y)/2)*(1/2))) y :=
    hux.fun_mul ((hγ ((x+y)/2)).comp y hmx)
  have hpz : HasDerivAt (fun t : ℝ => (z-t)*γ ((z+t)/2))
      ((-1)*γ ((z+y)/2)+(z-y)*(γ' ((z+y)/2)*(1/2))) y :=
    huz.fun_mul ((hγ ((z+y)/2)).comp y hmz)
  have he : ((-1)*γ ((x+y)/2)+(x-y)*(γ' ((x+y)/2)*(1/2)))-
      ((-1)*γ ((z+y)/2)+(z-y)*(γ' ((z+y)/2)*(1/2))) =
      tangentHeightDot γ γ' y ((z+y)/2)-tangentHeightDot γ γ' y ((x+y)/2) := by
    unfold tangentHeightDot
    ring
  rw [← he]
  exact hpx.fun_sub hpz

/-- Height change when the point of tangency moves, with cancellation
of the first derivative. -/
theorem tangentHeight_derivative_dot (γ γ' γ'' : ℝ→ℝ) (y a : ℝ)
    (hγ : HasDerivAt γ (γ' a) a)
    (hγ' : HasDerivAt γ' (γ'' a) a) :
    HasDerivAt (tangentHeightDot γ γ' y) (-(a-y)*γ'' a) a := by
  have hId : HasDerivAt (fun t : ℝ => t) 1 a := by
    exact hasDerivAt_id' a
  have hProd : HasDerivAt (fun t : ℝ => (t-y)*γ' t)
      (1*γ' a+(a-y)*γ'' a) a := (hId.sub_const y).fun_mul hγ'
  have he : γ' a-(1*γ' a+(a-y)*γ'' a)=-(a-y)*γ'' a := by ring
  rw [← he]
  exact hγ.fun_sub hProd

/-- Literal signed curvature integral identity, original equation (4.5).
It is proved by fundamental theorem of calculus on the actual interval
between the two midpoints; orientation is retained even when x<z. -/
theorem pairOscPhase_curvature_derivative_dot (γ γ' γ'' : ℝ→ℝ) (x z y : ℝ)
    (hγ : ∀ a, HasDerivAt γ (γ' a) a)
    (hγ' : ∀ a, HasDerivAt γ' (γ'' a) a)
    (hγ'' : Continuous γ'') :
    HasDerivAt (pairOscPhaseDot γ x z)
      (∫ a in ((z+y)/2)..((x+y)/2),(a-y)*γ'' a) y := by
  let A := (z+y)/2
  let B := (x+y)/2
  have hD (a : ℝ) (_ha : a∈uIcc A B) :
      HasDerivAt (tangentHeightDot γ γ' y) (-(a-y)*γ'' a) a :=
    tangentHeight_derivative_dot γ γ' γ'' y a (hγ a) (hγ' a)
  have hC : Continuous (fun a : ℝ => -(a-y)*γ'' a) :=
    (continuous_id.sub continuous_const).neg.mul hγ''
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable A B)
  have he : (∫ a in A..B,-((a-y)*γ'' a)) =
      tangentHeightDot γ γ' y B-tangentHeightDot γ γ' y A := by
    simpa only [neg_mul] using hh
  rw [intervalIntegral.integral_neg] at he
  have he' : (∫ a in A..B,(a-y)*γ'' a) =
      tangentHeightDot γ γ' y A-tangentHeightDot γ γ' y B := by linarith
  change HasDerivAt (pairOscPhaseDot γ x z) (∫ a in A..B,(a-y)*γ'' a) y
  rw [he']
  exact pairOscPhase_tangent_derivative_dot γ γ' x z y hγ

/-- Fixed-gap actual curvature integrals. The first moment is used
to prove affinity of the proxy, rather than assumed. -/
def gapMassDot (G : Set ℝ) (κ : ℝ→ℝ) : ℝ := ∫ a in G, κ a
def gapMomentDot (G : Set ℝ) (κ : ℝ→ℝ) : ℝ := ∫ a in G, a*κ a
def gapProxyDot (G : Set ℝ) (κ : ℝ→ℝ) (N t y : ℝ) : ℝ :=
  N/t + ∫ a in G,(a-y)*κ a

theorem gapProxy_affine_dot (G : Set ℝ) (κ : ℝ→ℝ) (N t y : ℝ)
    (hMass : IntegrableOn κ G) (hMoment : IntegrableOn (fun a=>a*κ a) G) :
    gapProxyDot G κ N t y = N/t+gapMomentDot G κ-y*gapMassDot G κ := by
  unfold gapProxyDot gapMassDot gapMomentDot
  have hEq : (∫ a in G,(a-y)*κ a) =
      ∫ a in G,a*κ a-y*κ a := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a => by ring
  rw [hEq,integral_sub hMoment (hMass.const_mul y),integral_const_mul]
  ring

/-- The actual proxy is affine in y with negative gap curvature mass
as derivative. -/
theorem gapProxy_hasDerivAt_dot (G : Set ℝ) (κ : ℝ→ℝ) (N t y : ℝ)
    (hMass : IntegrableOn κ G) (hMoment : IntegrableOn (fun a=>a*κ a) G) :
    HasDerivAt (gapProxyDot G κ N t) (-gapMassDot G κ) y := by
  have he : gapProxyDot G κ N t = fun y=>N/t+gapMomentDot G κ-y*gapMassDot G κ :=
    funext fun y=>gapProxy_affine_dot G κ N t y hMass hMoment
  rw [he]
  have hId : HasDerivAt (fun t : ℝ => t) 1 y := by
    exact hasDerivAt_id' y
  simpa only [one_mul] using
    ((hId.mul_const (gapMassDot G κ)).const_sub (N/t+gapMomentDot G κ))

/-- Positive curvature gives nonincreasing affine proxy. -/
theorem gapProxy_derivative_nonpos_dot (G : Set ℝ) (κ : ℝ→ℝ)
    (hG : MeasurableSet G) (hκ : ∀ a∈G,0≤κ a) :
    -gapMassDot G κ≤0 := by
  apply neg_nonpos.mpr
  unfold gapMassDot
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hG] with a ha
  exact hκ a ha

/-- Exact positive quantitative lower bound from the actual separation
of y below the gap. In the application N≥1, t is the shorter cell
length, and the curvature measure is κ da. -/
theorem gapProxy_positive_lower_dot (G : Set ℝ) (κ : ℝ→ℝ) {N t y : ℝ}
    (hN : 0<N) (ht : 0<t) (hG : MeasurableSet G)
    (hκ : ∀ a∈G,0≤κ a) (hsep : ∀ a∈G,N*t/2≤a-y)
    (hMass : IntegrableOn κ G) (hMoment : IntegrableOn (fun a=>a*κ a) G) :
    N/t*(1+t^2*gapMassDot G κ/2) ≤ gapProxyDot G κ N t y := by
  have hI : IntegrableOn (fun a => (a-y)*κ a) G := by
    have h := hMoment.sub (hMass.const_mul y)
    refine h.congr ?_
    exact Filter.Eventually.of_forall fun a => by
      change a*κ a-y*κ a=(a-y)*κ a
      ring
  have hle : (∫ a in G,(N*t/2)*κ a)≤∫ a in G,(a-y)*κ a := by
    apply integral_mono_ae (hMass.const_mul _) hI
    filter_upwards [ae_restrict_mem hG] with a ha
    exact mul_le_mul_of_nonneg_right (hsep a ha) (hκ a ha)
  rw [integral_const_mul] at hle
  unfold gapProxyDot
  unfold gapMassDot
  calc
    _ = N/t+(N*t/2)*(∫ a in G, κ a) := by
      field_simp [ht.ne']
    _ ≤ _ := add_le_add (le_refl _) hle

/-- The literal proxy error from a nonnegative bounded endpoint
curvature remainder. Vanishing true derivative is permitted. -/
theorem gapProxy_error_dot (G : Set ℝ) (κ : ℝ→ℝ) {N t y ρ q : ℝ}
    (hN : 0<N) (ht : 0<t) (hρ0 : 0≤ρ) (hρ : ρ≤4*N/t)
    (hq : q=(∫ a in G,(a-y)*κ a)+ρ) :
    |gapProxyDot G κ N t y-q|≤4*N/t := by
  unfold gapProxyDot
  rw [hq,abs_le]
  have hNt : 0<N/t := div_pos hN ht
  have h4 : 4*N/t=4*(N/t) := by ring
  rw [h4] at hρ ⊢
  constructor <;> linarith

#print axioms pairOscPhase_tangent_derivative_dot
#print axioms tangentHeight_derivative_dot
#print axioms pairOscPhase_curvature_derivative_dot
#print axioms gapProxy_affine_dot
#print axioms gapProxy_hasDerivAt_dot
#print axioms gapProxy_derivative_nonpos_dot
#print axioms gapProxy_positive_lower_dot
#print axioms gapProxy_error_dot
end Wigner.PaperOneTrapasso
