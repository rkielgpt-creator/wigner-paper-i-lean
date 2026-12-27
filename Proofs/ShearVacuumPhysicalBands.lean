module
public import ShearVacuumRankOne
public import SupplementGraphStreetPrinciple
public import WignerSupplementCoherentOffEnergyPointwiseDot
@[expose] public section
noncomputable section
namespace Flandrin.Graph
open InverseCutoff Wigner.SupplementPV
variable {d : ℕ} {P Q : Mat d}

/-- The actual normalized chirp on an open neighborhood satisfies (5.4)
in either energy order, including the mixed parameter derivative. -/
theorem physical_separated (hp : P.IsSymm) (hq : Q.IsSymm) : SeparatedEstimate P Q := by
  obtain ⟨t,ht,hp'⟩ := coherent_physical_local P Q hp hq
  obtain ⟨r,C,c,hr,hrt,hC,hc,hs⟩ := actualNormalized_pointwise_separated_band_dot P Q
    (Matrix.isHermitian_iff_isSymm.mpr hp) (Matrix.isHermitian_iff_isSymm.mpr hq)
    (a:=1) one_pos ht
  exact ⟨r,C,c,hr,hC,hc,hs (localPhysical P Q)
    (fun p h => hp' p (Metric.ball_subset_ball hrt h))⟩

theorem physical_profile_norm (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (h₁ : SpProfileInput P Q) (h₂ : SpProfileInput Q P) :
    ProfileNorm P Q :=
  mask_norm hd hp hq h₁ h₂ (physical_separated hp.isHermitian.isSymm hq.isHermitian.isSymm)

theorem shear_profile_norm (hd : 0 < d) (h : LocalStreetRadon) (ε : ℝ) :
    ProfileNorm (shearAxis d ε) (shearAxis d (-ε)) :=
  mask_from_street hd (h.mode ε)
    (physical_separated (shearAxis_symmetric d ε) (shearAxis_symmetric d (-ε)))

#print axioms physical_separated
#print axioms physical_profile_norm
#print axioms shear_profile_norm
end Flandrin.Graph
