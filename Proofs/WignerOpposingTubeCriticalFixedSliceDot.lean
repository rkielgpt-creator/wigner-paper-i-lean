module
public import WignerOpposingTubeCriticalSharpSupportDot
public import WignerOpposingTubeAffineSliceDot
public import WignerOpposingTubeFresnelPacketDot
@[expose] public section

/-! Exact fixed-scale and fixed-frequency-ratio slice of the full
inverse critical chart. Its free coordinates are the author's Packet
(w,z,t)=(input energy,time,output energy), followed by the Morse
variable. This is an isometric affine slice of the true joint
parameter space; ordinary free derivatives gain no scale factors. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

def tubeCriticalSliceZeroIso : (TubePacketCoord×ℝ)→ₗᵢ[ℝ](TubeCriticalParam×ℝ) where
  toLinearMap:=
    {toFun:=fun x=>((0,(0,(x.1.2.1,(x.1.2.2,x.1.1)))),x.2)
     map_add':=by intro x y; ext <;> simp
     map_smul':=by intro c x; ext <;> simp}
  norm_map':=by
    intro x
    change ‖(((0:Fin 6→ℝ),(0:ℝ),(x.1.2.1,(x.1.2.2,x.1.1))),x.2)‖=‖x‖
    simp only [Prod.norm_def,norm_zero]
    simp only [max_assoc, max_left_comm, max_comm,max_self,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]

def tubeCriticalSliceAttach (s:Fin 6→ℝ) (ν:ℝ)
    (x:TubePacketCoord×ℝ):TubeCriticalParam×ℝ:=
  ((s,(ν,(x.1.2.1,(x.1.2.2,x.1.1)))),x.2)

theorem tubeCriticalSliceAttach_affine (s:Fin 6→ℝ) (ν:ℝ) (x:TubePacketCoord×ℝ):
    tubeCriticalSliceAttach s ν x=
      ((s,(ν,(0,(0,0)))),0)+tubeCriticalSliceZeroIso x:=by
  simp [tubeCriticalSliceAttach,tubeCriticalSliceZeroIso]

theorem tubeCriticalSliceAttach_isometry (s:Fin 6→ℝ) (ν:ℝ):
    Isometry (tubeCriticalSliceAttach s ν):=by
  apply Isometry.of_dist_eq
  intro x y
  rw [tubeCriticalSliceAttach_affine,tubeCriticalSliceAttach_affine,dist_eq_norm,dist_eq_norm,
    add_sub_add_left_eq_sub,←map_sub,tubeCriticalSliceZeroIso.norm_map]

def tubeCriticalFixedMorseAmplitude (s:Fin 6→ℝ) (ν:ℝ)
    (H:TubeCriticalParam×ℝ→ℂ):TubePacketCoord×ℝ→ℂ:=
  H∘tubeCriticalSliceAttach s ν

theorem tubeCriticalFixedMorseAmplitude_smooth_jet_le (s:Fin 6→ℝ) (ν:ℝ)
    {H:TubeCriticalParam×ℝ→ℂ} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (tubeCriticalFixedMorseAmplitude s ν H) ∧
    ∀ n (x:TubePacketCoord×ℝ),
      ‖iteratedFDeriv ℝ n (tubeCriticalFixedMorseAmplitude s ν H) x‖≤
      ‖iteratedFDeriv ℝ n H (tubeCriticalSliceAttach s ν x)‖:=by
  let a:TubeCriticalParam×ℝ:=((s,(ν,(0,(0,0)))),0)
  have he:tubeCriticalFixedMorseAmplitude s ν H=fun x=>H (a+tubeCriticalSliceZeroIso x):=by
    funext x
    exact congrArg H (tubeCriticalSliceAttach_affine s ν x)
  rw [he]
  constructor
  · exact hH.comp (contDiff_const.add tubeCriticalSliceZeroIso.toContinuousLinearMap.contDiff)
  · intro n x
    rw [tubeCriticalSliceAttach_affine]
    exact affineSlice_norm_iteratedFDeriv_le_dot a tubeCriticalSliceZeroIso (hH.contDiffAt.of_le (by simp))

theorem tubeCriticalFixedMorseAmplitude_support (s:Fin 6→ℝ) (ν:ℝ)
    {H:TubeCriticalParam×ℝ→ℂ} {K':Set (TubeCriticalParam×ℝ)}
    (hK':IsCompact K') (hs:Function.support H⊆K'):
    let Kfix:=tubeCriticalSliceAttach s ν ⁻¹' K'
    IsCompact Kfix ∧ tsupport (tubeCriticalFixedMorseAmplitude s ν H)⊆Kfix :=by
  intro Kfix
  have hk:IsCompact Kfix:=(tubeCriticalSliceAttach_isometry s ν).isClosedEmbedding.isCompact_preimage hK'
  refine ⟨hk,closure_minimal ?_ hk.isClosed⟩
  intro x hx
  exact hs hx

theorem tubeCriticalFixedMorseAmplitude_jet_zero (s:Fin 6→ℝ) (ν:ℝ)
    {H:TubeCriticalParam×ℝ→ℂ} {K':Set (TubeCriticalParam×ℝ)}
    (hK':IsCompact K') (hs:Function.support H⊆K') (n:ℕ)
    {x:TubePacketCoord×ℝ} (hx:tubeCriticalSliceAttach s ν x∉K'):
    iteratedFDeriv ℝ n (tubeCriticalFixedMorseAmplitude s ν H) x=0:=by
  have hS:tsupport (tubeCriticalFixedMorseAmplitude s ν H)⊆
      tubeCriticalSliceAttach s ν ⁻¹' K' :=
    (tubeCriticalFixedMorseAmplitude_support s ν hK' hs).2
  by_contra hn
  exact hx (hS (support_iteratedFDeriv_subset (𝕜:=ℝ) n hn))

/-- Fixed parameters do not change the z,U,V or g support after the
triangular angular Morse map. The support projection is compact and
is inside the actual temporal/energy collar selected by D and E. -/
theorem tubeCriticalFixedMorseAmplitude_packetSupport
    (e:ℝ) (flip positive:Bool) (s:Fin 6→ℝ) (ν:ℝ)
    (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ) (Ω:TubeCriticalParam→ℝ)
    {H:TubeCriticalParam×ℝ→ℂ} {M:ℝ}
    {a b c d z₀ z₁:ℝ}
    (hD:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hE:tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hM:∀ p w,w∉Icc (-M) M→H (p,w)=0)
    (hK':IsCompact (tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8))))
    (hs:Function.support H⊆tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8))):
    ∃ K:Set TubePacketCoord,IsCompact K ∧
      K⊆Ioo a b×ˢ (Icc z₀ z₁×ˢ Ioo c d) ∧
      Function.support (tubeCriticalFixedMorseAmplitude s ν H)⊆K×ˢ Icc (-M) M ∧
      (∀ x v,v∉Icc (-M) M→tubeCriticalFixedMorseAmplitude s ν H (x,v)=0):=by
  let K':Set (TubeCriticalParam×ℝ):=
    tubeTriangular (tubeCriticalMorseCoord positive flip) ''
      (tubeCriticalParamSupport e χ D E Ω×ˢ Icc (-(1/8:ℝ)) (1/8))
  let Kfix:=tubeCriticalSliceAttach s ν ⁻¹' K'
  have hkc:IsCompact Kfix:=(tubeCriticalFixedMorseAmplitude_support s ν hK' hs).1
  have hsup:tsupport (tubeCriticalFixedMorseAmplitude s ν H)⊆Kfix:=
    (tubeCriticalFixedMorseAmplitude_support s ν hK' hs).2
  refine ⟨Prod.fst '' Kfix,hkc.image continuous_fst,?_,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    rcases hy with ⟨p,hp,heq⟩
    have he:p.1=(tubeCriticalSliceAttach s ν y).1:=by
      have hf := congrArg Prod.fst heq
      exact hf
    have hd:=hD hp.1.1.1.2
    have hE' := hE hp.1.1.2
    rw [he] at hd hE'
    change y.1.2.1∈Icc z₀ z₁ ∧ s 5∈(univ:Set ℝ) at hd
    change y.1.2.2∈Ioo c d ∧ y.1.1∈Ioo a b at hE'
    exact ⟨hE'.2,hd.1,hE'.1⟩
  · intro y hy
    refine ⟨⟨y,hsup (subset_tsupport _ hy),rfl⟩,?_⟩
    by_contra hn
    exact hy (hM (tubeCriticalSliceAttach s ν y).1 y.2 hn)
  · intro x v hx
    exact hM (tubeCriticalSliceAttach s ν (x,v)).1 v hx

#print axioms tubeCriticalSliceAttach_affine
#print axioms tubeCriticalSliceAttach_isometry
#print axioms tubeCriticalFixedMorseAmplitude_smooth_jet_le
#print axioms tubeCriticalFixedMorseAmplitude_support
#print axioms tubeCriticalFixedMorseAmplitude_jet_zero
#print axioms tubeCriticalFixedMorseAmplitude_packetSupport
end Wigner.Opposing.Tube
