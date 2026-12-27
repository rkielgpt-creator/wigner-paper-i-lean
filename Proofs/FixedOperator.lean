module
public import FixedAffineSchwartz
public import FixedPullback
@[expose] public section

/-! Theorem 2.9 in the original physical coordinates, reduced solely to
the scalar integral estimate of Supplement Proposition 1.3. The conclusion
specifies the Weyl form on every pair with Schwartz representatives and
a unique self-adjoint extension on L². -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Matrix
open scoped Matrix SchwartzMap ComplexInnerProductSpace

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem commuting_cut_bound (A : ι → Quad d) (l : ι → Phase d) (c T : ι → ℝ)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) (φ : (ι → Bool) → Prop)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ r : ℕ, ∀ S : Finset ι, ScalarEstimate (↥S) (Fin r) B)
    (f g : 𝓢(Vec d,ℂ)) :
    ‖∫ x in booleanCut A l c T φ, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x
      ∂phaseVolume d‖ ≤ 4^Fintype.card ι * B * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  obtain ⟨r,n,S,t,a,Q,b,v,k,hd,hs,hp,hQ,hc,hq⟩ := fc_normal A l c ha hb
  subst d
  let D : FlatData ι n := ⟨Q,b,v,k,fun i => (hQ i).1,fun i => (hQ i).2,hc⟩
  refine cut_schwartz_transport _ ((splitP _).symm t) _ (canonical_matrix S hs) ?_ f g
  rw [canonical_pullback A l c T φ S hs t a D hq]
  exact D.schwartz_boolean_bound (fun j i => a i j) (-T) hB (h r) (fun j i => hp i j)
    (flipBits φ)

theorem commuting_cut_operator (A : ι → Quad d) (l : ι → Phase d) (c T : ι → ℝ)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) (φ : (ι → Bool) → Prop)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ r : ℕ, ∀ S : Finset ι, ScalarEstimate (↥S) (Fin r) B) :
    ∃! L : PhysicalH d →L[ℂ] PhysicalH d, ‖L‖ ≤ 4^Fintype.card ι * B ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in booleanCut A l c T φ, wignerPhase F G x ∂phaseVolume d) = ⟪G,L F⟫ := by
  obtain ⟨L,hL,hsa,hr⟩ := schwartz_cut_operator _ (by positivity)
    (commuting_cut_bound A l c T ha hb φ hB h)
  exact ⟨L,⟨hL,hsa,hr⟩,fun M hM => schwartz_cut_unique hM.2.2 hr⟩

#print axioms commuting_cut_bound
#print axioms commuting_cut_operator
end Flandrin.FixedCount
