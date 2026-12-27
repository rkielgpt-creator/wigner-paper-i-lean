module
public import SupplementGraphInfinitesimal
public import SupplementGraphContinuity

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set

abbrev Curve (d : ℕ) := ℝ → FockH d →L[ℂ] PhysicalH d

variable {F D : Curve d} {x y : ℝ}

def DerivCore (F D : Curve d) (t : ℝ) : Prop :=
  ∀ z w, HasDerivAt (fun u => ⟪packetLp w,F u (xPacket z)⟫)
    ⟪packetLp w,D t (xPacket z)⟫ t

def Joint (D : Curve d) := Continuous (fun p : FockH d × ℝ => D p.2 p.1)

theorem Joint.eval (h : Joint D) (v : FockH d) : Continuous (fun t => D t v) :=
  (show Continuous (fun p : FockH d × ℝ => D p.2 p.1) from h).comp
    (continuous_const.prodMk continuous_id)

theorem fundamental_packet (hc : Joint D)
    (h : ∀ t ∈ uIcc x y, DerivCore F D t) (z : Params d) :
    (∫ t in x..y,D t (xPacket z)) = F y (xPacket z) - F x (xPacket z) := by
  let v := xPacket z
  have he : innerSL ℂ (∫ t in x..y,D t v) = innerSL ℂ (F y v - F x v) := by
    apply ContinuousLinearMap.ext_on (packet_span_dense d)
    rintro _ ⟨w,rfl⟩
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ⟪packetLp w,F t v⟫) (f' := fun t => ⟪packetLp w,D t v⟫)
      (fun t ht => h t ht z w) ((continuous_const.inner (hc.eval v)).intervalIntegrable x y)
    have hq := (innerSL ℂ (packetLp w)).intervalIntegral_comp_comm
      ((hc.eval v).intervalIntegrable (μ := volume) x y)
    change (∫ t in x..y, ⟪packetLp w,D t v⟫) = ⟪packetLp w,∫ t in x..y, D t v⟫ at hq
    rw [hq,←inner_sub_right] at hh
    have ht := congrArg conj hh
    simp only [inner_conj_symm] at ht
    exact ht
  exact ext_inner_right ℂ (fun u => DFunLike.congr_fun he u)

theorem fundamental_full (hd : 0 < d) (hc : Joint D)
    (h : ∀ t ∈ uIcc x y, DerivCore F D t) (v : FockH d) :
    (∫ t in x..y,D t v) = F y v - F x v := by
  let A : FockH d →L[ℂ] PhysicalH d :=
    { toFun := fun z => ∫ t in x..y,D t z
      map_add' := by
        intro z w
        simp only [map_add]
        exact intervalIntegral.integral_add ((hc.eval z).intervalIntegrable x y)
          ((hc.eval w).intervalIntegrable x y)
      map_smul' := by
        intro c z
        simp only [map_smul,RingHom.id_apply,intervalIntegral.integral_smul]
      cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun z t => D t z) hc x y }
  have he : A = F y - F x := by
    apply ContinuousLinearMap.ext_on (xPacket_dense hd)
    rintro _ ⟨z,rfl⟩
    exact fundamental_packet hc h z
  exact DFunLike.congr_fun he v

#print axioms fundamental_full
end Flandrin.Graph
