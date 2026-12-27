module
public import WignerOpposingTubeNonstatPhysicalUniformJetsDot
public import OpposingTemporalLocalAmplitude

@[expose] public section

/-! Actual middle-angle temporal packet, at a fixed physical angle.
The free variable order is exactly (w,(z,t)), matching the author's
Stationary.entry. Restriction to θ is norm-one in the product norm.
The original smooth zero-extended physical amplitude and the uniform
ordinary jets come from the actual retained chart and cutoff, not an
assumed temporal packet. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter MeasureTheory
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

def tubeMiddleFreeInsertDot : TubeNonstatFreeCoord→ₗᵢ[ℝ](TubeNonstatFreeCoord×ℝ) where
  toLinearMap :=
    {toFun:=fun x=>(x,0)
     map_add':=by intro x y; simp
     map_smul':=by intro r x; simp}
  norm_map':=by intro x; simp [Prod.norm_def]

theorem tube_middle_free_insert_dot (x : TubeNonstatFreeCoord) :
    tubeMiddleFreeInsertDot x=(x,0) := rfl

/-- No derivative is taken in θ. This is the genuine restriction of
the ordinary mixed derivative of the actual unpartitioned amplitude. -/
theorem tube_middle_fixed_angle_jet_dot
    {F : TubeNonstatFreeCoord×ℝ→ℂ} (hF : ContDiff ℝ ∞ F)
    (θ : ℝ) (x : TubeNonstatFreeCoord) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : TubeNonstatFreeCoord=>F (y,θ)) x‖ ≤
      ‖iteratedFDeriv ℝ k F (x,θ)‖ := by
  let L:=tubeMiddleFreeInsertDot.toContinuousLinearMap
  let u : TubeNonstatFreeCoord×ℝ:=(0,θ)
  let G:=fun y : TubeNonstatFreeCoord×ℝ=>F (u+y)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have hshift (y : TubeNonstatFreeCoord) : u+L y=(y,θ) := by
    change (0,θ)+tubeMiddleFreeInsertDot y=_
    simp [tube_middle_free_insert_dot]
  have he : (G ∘ L)=(fun y : TubeNonstatFreeCoord=>F (y,θ)) := by
    funext y
    change F (u+L y)=_
    rw [hshift]
  have hD:=L.iteratedFDeriv_comp_right hG x (i:=k) (by simp)
  have he' : iteratedFDeriv ℝ k G (L x)=iteratedFDeriv ℝ k F (x,θ) := by
    change iteratedFDeriv ℝ k (fun y=>F (u+y)) (L x)=_
    rw [iteratedFDeriv_comp_add_left,hshift]
  rw [←he,hD,he']
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le
    (iteratedFDeriv ℝ k F (x,θ)) (fun _=>tubeMiddleFreeInsertDot)

def tubeMiddleTemporalHDot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (R q η g θ : ℝ) (z w t : ℝ) : ℂ :=
  tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((w,(z,t)),θ)

theorem tube_middle_temporal_entry_dot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (R q η g θ : ℝ) :
    Function.uncurry (entry (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ)) =
      (fun x : TubeNonstatFreeCoord=>
        tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g (x,θ)) := rfl

/-- The physical E cutoff has a strict padded energy margin, and D
has its actual closed time support. The fixed angle slice cannot
enlarge either support. -/
theorem tube_middle_temporal_interior_dot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (R q η g θ a b c d z₀ z₁ : ℝ)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hES : tsupport E⊆Ioo c d×ˢ Ioo a b) :
    interior a b c d z₀ z₁
      (entry (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ)) := by
  unfold Flandrin.OpposingTemporal.Stationary.interior
  rw [tube_middle_temporal_entry_dot]
  let S : Set TubeNonstatFreeCoord :=
    (fun x : TubeNonstatFreeCoord=>(x,θ)) ⁻¹' tubeNonstatDESupport g D E
  have hS : IsClosed S := (tubeNonstatDESupport_closed g D E).preimage
    (continuous_id.prodMk continuous_const)
  have hsup : tsupport (fun x : TubeNonstatFreeCoord=>
      tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g (x,θ))⊆S := by
    apply closure_minimal _ hS
    intro x hx
    exact tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E (1/R) q η g
      (subset_tsupport _ hx)
  intro x hx
  have h := hsup hx
  have hd := hDS h.1
  have he := hES h.2
  exact ⟨he.2,hd.1,he.1⟩

/-- Actual source-controlled fixed-θ Amplitude and Packet with p=q,
lambda=R*q and unit temporal density ρ=1. In particular q³≤lambda
is exactly the retained physical q²≤R condition, not an additional
frequency assumption. -/
theorem tube_middle_actual_packet_uniform_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G : ℝ}
    (hz₀ : 0<z₀) (ha : 0<a) (hc : 0<c) (hηmax : 0≤ηmax)
    (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2 : high=true→z₁≤2)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ C : ℝ,0<C ∧∀ {R q η g θ : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
      0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→
      θ∈Icc (0:ℝ) (2*Real.pi) →
      Packet a b c d z₀ z₁ C (R*q) q 1
        (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ) := by
  have hES' : tsupport E⊆Icc c d×ˢ Icc a b :=
    hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hKind (k : Fin 11) := tube_actual_nonstat_base_uniform_jets high e Q j (k:ℕ)
    hL hχ hχS hζ hMid hD hE hz₀ ha hc hηmax hgmin hG hDS hES' hz2 hsmall hsmall2
  choose Ck hCk hJets using hKind
  let C := 1+∑ k : Fin 11,Ck k
  have hC : 0<C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg (fun k _=>(hCk k).le))
  refine ⟨C,hC,?_⟩
  intro R q η g θ hR hq hqR hRη hη hηm hgm hgG hmid hθ
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hg0 : g≠0 := abs_pos.mp (hgmin.trans_le hgm)
  have hgδ : |η*g|≤ηmax*G := by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul hηm hgG (abs_nonneg _) hηmax
  have hb : 0<shearB e := by unfold shearB; positivity
  have hs : 2*shearB e*|η*g|≤1 :=
    (mul_le_mul_of_nonneg_left hgδ (by positivity)).trans hsmall
  have hs2 : shearB e*(η*g)^2<1 := by
    rw [←sq_abs (η*g)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hgδ 2) hb.le).trans_lt hsmall2
  have hS := tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE hz₀ ha hc hDS hES'
    (by positivity : 0<1/R) hq0 hη hg0 hs hs2
  let H:=tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ
  have hAmp : Amplitude a b c d z₀ z₁ C q H := by
    refine ⟨hC.le,tube_middle_temporal_interior_dot high e L Q j χ ζ FreqMid D E R q η g θ
      a b c d z₀ z₁ hDS hES,?_,?_⟩
    · intro x _
      rw [show Function.uncurry (entry H)=
        fun y : TubeNonstatFreeCoord=>tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g (y,θ) by
          exact tube_middle_temporal_entry_dot high e L Q j χ ζ FreqMid D E R q η g θ]
      exact (hS.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    · intro k hk x _
      let i : Fin 11:=⟨k,by omega⟩
      have hCi : Ck i≤C :=
        (Finset.single_le_sum (fun k _=>(hCk k).le) (Finset.mem_univ i)).trans (by
          dsimp [C]; linarith)
      have hh := hJets i hR hq hqR hRη hη hηm hgm hgG hmid (x,θ) hθ
      change ‖iteratedFDeriv ℝ k (Function.uncurry (entry H)) x‖≤C*q^k
      rw [show Function.uncurry (entry H)=
        fun y : TubeNonstatFreeCoord=>tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g (y,θ) by
          exact tube_middle_temporal_entry_dot high e L Q j χ ζ FreqMid D E R q η g θ]
      exact (tube_middle_fixed_angle_jet_dot hS θ x k).trans
        (hh.trans (mul_le_mul_of_nonneg_right hCi (pow_nonneg hq0.le _)))
  exact hAmp.packet hab hcd hz hq (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hqR hq0.le)
    one_pos le_rfl

#print axioms tube_middle_fixed_angle_jet_dot
#print axioms tube_middle_temporal_entry_dot
#print axioms tube_middle_temporal_interior_dot
#print axioms tube_middle_actual_packet_uniform_dot
end Wigner.Opposing.Tube
end
