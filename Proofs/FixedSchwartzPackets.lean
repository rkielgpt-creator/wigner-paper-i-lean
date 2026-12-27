module
public import FixedPacketGaussianDot
public import FixedCountGaussian

@[expose] public section

/-! The normalized packets in the Schwartz topology and the generating
packets of the physical Hermite expansion differ by the parameter
substitution u ↦ (√2/2)u and a fixed dimensional normalization. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter WignerPaperIFixedPacket Set
open scoped SchwartzMap

variable {n : ℕ}

def hermiteParam (u : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (Real.sqrt 2:ℂ) * u i / 2

def gaussianNorm (n : ℕ) : ℂ :=
  (((Real.pi ^ (-(1/4:ℝ))) : ℝ) : ℂ) ^ n

theorem normalizedPacket_vec (u : Fin n → ℂ) (x : Vec n) :
    normalizedPacket n u x = gaussianNorm n * packetVec (hermiteParam u) x := by
  rw [normalizedPacket_apply,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,gaussianNorm]
  unfold packetVec packetTensor hermiteParam hermitePacket
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [div_pow, mul_pow,hs]
  ring

theorem normalizedPacket_L2 (u : Fin n → ℂ) :
    (normalizedPacket n u).toLp 2 volume = gaussianNorm n • packetLp (hermiteParam u) := by
  apply Lp.ext
  filter_upwards [(normalizedPacket n u).coeFn_toLp (p := 2) two_ne_zero volume,
    Lp.coeFn_smul (gaussianNorm n) (packetLp (hermiteParam u)),
    packetLp_ae (hermiteParam u)] with x h1 h2 h3
  rw [h1,h2,Pi.smul_apply,h3,smul_eq_mul,normalizedPacket_vec]

/-- Every vector in the normalized Schwartz span is an ordinary finite
linear combination of the unnormalized physical packets. -/
theorem normalizedSpan_L2 (f : 𝓢(Vec n,ℂ))
    (hf : f ∈ Submodule.span ℂ (range (normalizedPacket n))) :
    ∃ (S : Finset (Fin n → ℂ)) (c : ↥S → ℂ) (z : ↥S → Fin n → ℂ),
      f.toLp 2 volume = ∑ i, c i • packetLp (z i) := by
  classical
  obtain ⟨k, hk⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨k.support,fun i => k i.val * gaussianNorm n,fun i => hermiteParam i.val,?_⟩
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume f = _
  rw [← hk, Finsupp.sum, map_sum]
  simp_rw [map_smul, SchwartzMap.toLpCLM_apply, normalizedPacket_L2, smul_smul]
  exact (Finset.sum_coe_sort k.support
    (fun i => (k i * gaussianNorm n) • packetLp (hermiteParam i))).symm

#print axioms normalizedPacket_L2
#print axioms normalizedSpan_L2
#print axioms WignerPaperIFixedPacket.modulated_dense
#print axioms WignerPaperIFixedPacket.normalizedPacket_dense
end Flandrin.FixedCount

