module
public import WignerOpposingTubeHighPhysicalPhaseDot
public import WignerOpposingTubeAffineSliceDot
public import OpposingNonstationary
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Exterior-energy time integration in §6.4. The angular phase is
constant in z even at a large harmonic. The normalized denominator
divides by the true total energy, not by a bounded energy panel. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real Filter
open scoped ContDiff Interval Topology
open Flandrin.OpposingByParts Flandrin.OpposingCutoff

section Line
variable {F G:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def tubeExteriorLineIsoDot (v:F) (hv:‖v‖=1):ℝ→ₗᵢ[ℝ]F where
  toLinearMap:=
    {toFun:=fun s=>s•v
     map_add':=fun a b=>add_smul a b v
     map_smul':=fun a b=>mul_smul a b v}
  norm_map':=fun s=>by change ‖s • v‖ = ‖s‖; rw [norm_smul,hv,mul_one]

theorem tube_exterior_line_jet_dot (a v:F) (hv:‖v‖=1) {f:F→G} {z:ℝ}
    (hf:ContDiffAt ℝ ∞ f (a+z•v)) :
    ContDiffAt ℝ ∞ (fun w:ℝ=>f (a+w•v)) z ∧
      ∀ n:ℕ,‖iteratedDeriv n (fun w:ℝ=>f (a+w•v)) z‖≤
        ‖iteratedFDeriv ℝ n f (a+z•v)‖:=by
  have h:=affineSlice_allJets_le_dot a (tubeExteriorLineIsoDot v hv) hf
  refine ⟨h.1,fun n=>?_⟩
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h.2 n

theorem tube_exterior_smooth_deriv_dot {f:ℝ→G} {z:ℝ}
    (hf:ContDiffAt ℝ ∞ f z):
    ContDiffAt ℝ ∞ (deriv f) z:=hf.derivWithin (by simp)

theorem tube_exterior_deriv_hasDerivAt_dot {f:ℝ→G} {z:ℝ}
    (hf:ContDiffAt ℝ ∞ f z):
    HasDerivAt (deriv f) (deriv (deriv f) z) z:=
  ((tube_exterior_smooth_deriv_dot hf).differentiableAt (by simp)).hasDerivAt

end Line

def tubeExteriorBandA (b h γ:ℝ) (z:ℝ):ℝ:=highA b ((h,γ),z)
def tubeExteriorBandC (b h γ:ℝ) (z:ℝ):ℝ:=highC b ((h,γ),z)

theorem tube_exterior_band_slice_dot {b:ℝ} (hb:0<b) {h γ z:ℝ}
    (hp:((h,γ),z)∈normalizedDomain b):
    (ContDiffAt ℝ ∞ (tubeExteriorBandA b h γ) z ∧
      ∀ n:ℕ,‖iteratedDeriv n (tubeExteriorBandA b h γ) z‖≤
        ‖iteratedFDeriv ℝ n (highA b) ((h,γ),z)‖) ∧
    (ContDiffAt ℝ ∞ (tubeExteriorBandC b h γ) z ∧
      ∀ n:ℕ,‖iteratedDeriv n (tubeExteriorBandC b h γ) z‖≤
        ‖iteratedFDeriv ℝ n (highC b) ((h,γ),z)‖):=by
  let a:BandPoint:=((h,γ),0)
  let v:BandPoint:=((0,0),1)
  have hv:‖v‖=1:=by norm_num [v,Prod.norm_def]
  have hpEq(w:ℝ):a+w•v=((h,γ),w):=by simp [a,v]
  have hfA:ContDiffAt ℝ ∞ (highA b) (a+z•v):=by
    rw [hpEq]
    exact (highA_smooth hb).contDiffAt ((normalizedDomain_open b).mem_nhds hp)
  have hfC:ContDiffAt ℝ ∞ (highC b) (a+z•v):=by
    rw [hpEq]
    exact (highC_smooth hb).contDiffAt ((normalizedDomain_open b).mem_nhds hp)
  exact ⟨by unfold tubeExteriorBandA; simpa only [hpEq] using tube_exterior_line_jet_dot a v hv hfA,
    by unfold tubeExteriorBandC; simpa only [hpEq] using tube_exterior_line_jet_dot a v hv hfC⟩

/-- Uniform ordinary z jets through order three on the actual positive
chart, including the compact intermediate interval h=1. -/
theorem tube_exterior_band_jets_dot {b δ z₀ z₁:ℝ}
    (hb:0<b) (hδ:0≤δ) (hsmall:b*δ^2<1) (hz₀:0<z₀) (hz:z₀≤z₁):
    ∃ m B:ℝ,0<m ∧ 1≤B ∧
      ∀ {h γ z:ℝ},h∈Icc 0 1→|γ|≤δ→z∈Icc z₀ z₁→
        let A:=tubeExteriorBandA b h γ
        let C:=tubeExteriorBandC b h γ
        ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ C z ∧
        m≤deriv A z ∧ m≤deriv C z ∧
        ∀ n:ℕ,n≤3→‖iteratedDeriv n A z‖≤B ∧ ‖iteratedDeriv n C z‖≤B:=by
  obtain ⟨m,hm,hpos,hjets⟩:=tube_high_collar_uniform hb hδ hsmall hz₀ hz
  choose B hB hJ using hjets
  let Bmax:=1+B 0+B 1+B 2+B 3
  have hBmax:1≤Bmax:=by dsimp [Bmax]; linarith [hB 0,hB 1,hB 2,hB 3]
  refine ⟨m,Bmax,hm,hBmax,?_⟩
  intro h γ z hh hγ hz' A C
  have hp:((h,γ),z)∈(Icc 0 1×ˢ Icc (-δ) δ)×ˢ Icc z₀ z₁:=
    ⟨⟨hh,abs_le.mp hγ⟩,hz'⟩
  obtain ⟨hdom,ha,hc⟩:=hpos _ hp
  obtain ⟨hA,hC⟩:=tube_exterior_band_slice_dot hb hdom
  have hda:deriv A z=bandDz (highA b) ((h,γ),z):=
    (bandDz_actual hb .highFirst hdom).deriv
  have hdc:deriv C z=bandDz (highC b) ((h,γ),z):=
    (bandDz_actual hb .highSecond hdom).deriv
  refine ⟨hA.1,hC.1,by rw [hda]; exact ha.le,by rw [hdc]; exact hc.le,?_⟩
  intro n hn
  have hBn:B n≤Bmax:=by
    have hcases:n=0∨n=1∨n=2∨n=3:=by omega
    rcases hcases with h|h|h|h <;> subst n <;> dsimp [Bmax] <;>
      linarith [hB 0,hB 1,hB 2,hB 3]
  exact ⟨(hA.2 n).trans ((hJ n _ hp).1.trans hBn),
    (hC.2 n).trans ((hJ n _ hp).2.trans hBn)⟩

/-- The quantitative energy exclusion and its normalization. A small
positive total energy or a sufficiently large one is uniformly
nonstationary, independently of the split U,V. -/
theorem tube_exterior_slope_lower_dot {m B U V a c:ℝ}
    (hm:0<m) (hB:1≤B) (hU:0≤U) (hV:0≤V)
    (ha:m≤a) (hc:m≤c) (haB:a≤B) (hcB:c≤B)
    (hE:U+V≤1/(2*B)∨max 1 (2/m)≤U+V):
    min (1/4) (m/4)≤ |(1-a*U-c*V)/(1+U+V)|:=by
  have hden:0<1+U+V:=by positivity
  have hM:m*(U+V)≤a*U+c*V:=by nlinarith only
    [mul_le_mul_of_nonneg_right ha hU,mul_le_mul_of_nonneg_right hc hV]
  have hL:a*U+c*V≤B*(U+V):=by nlinarith only
    [mul_le_mul_of_nonneg_right haB hU,mul_le_mul_of_nonneg_right hcB hV]
  rw [abs_div,abs_of_pos hden]
  rcases hE with hE|hE
  · apply (min_le_left (1/4:ℝ) (m/4)).trans
    apply (le_div_iff₀ hden).2
    have hBs:B*(U+V)≤1/2:=by
      have t:U+V≤(1/2)/B:=by convert hE using 1; ring
      rw [mul_comm]; exact (le_div_iff₀ (zero_lt_one.trans_le hB)).mp t
    have hS:U+V≤1/2:=by
      exact (le_mul_of_one_le_left (add_nonneg hU hV) hB).trans hBs
    have hnum:0≤1-a*U-c*V:=by linarith only [hL,hBs]
    rw [abs_of_nonneg hnum]
    linarith only [hL,hBs,hS]
  · apply (min_le_right (1/4:ℝ) (m/4)).trans
    apply (le_div_iff₀ hden).2
    have hS:1≤U+V:=(le_max_left _ _).trans hE
    have ht:2≤m*(U+V):=by
      have t:2/m≤U+V:=(le_max_right _ _).trans hE
      nlinarith only [(div_le_iff₀ hm).mp t]
    have hnum:1-a*U-c*V≤0:=by linarith only [hM,ht]
    rw [abs_of_nonpos hnum]
    nlinarith only [hM,ht,mul_le_mul_of_nonneg_left hS hm.le]

theorem tube_exterior_normalized_jet_bound_dot {U V a c B:ℝ}
    (hU:0≤U) (hV:0≤V) (hB:0≤B) (ha:|a|≤B) (hc:|c|≤B):
    |(-a*U-c*V)/(1+U+V)|≤B:=by
  have hden:0<1+U+V:=by positivity
  rw [abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    |-a*U-c*V| ≤ |-a*U|+|c*V| := abs_sub _ _
    _ = |a| * U+|c| * V:=by rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hU,abs_of_nonneg hV]
    _ ≤ B*U+B*V:=add_le_add (mul_le_mul_of_nonneg_right ha hU)
      (mul_le_mul_of_nonneg_right hc hV)
    _ ≤ B*(1+U+V):=by nlinarith only [hB]

/-- The actual exterior time bound with literal harmonic phase. N=2
suffices for the paper's geometric band sum. The assumptions here are
only ordinary coefficient/amplitude jets; the next modules instantiate
them with the true normalized Gaussian and cutoffs. -/
theorem tube_exterior_time_twice_dot {b q η g U V θ Λ z₀ z₁ m B C:ℝ}
    (n:ℕ) {H:ℝ→ℂ}
    (hΛ:0<Λ) (hz:z₀≤z₁) (hm:0<m) (hB:1≤B) (hC:0≤C)
    (hU:0≤U) (hV:0≤V)
    (hE:U+V≤1/(2*B)∨max 1 (2/m)≤U+V)
    (hA:∀ z∈Icc z₀ z₁,
      let A:=tubeExteriorBandA b (1/q) (η*g)
      let D:=tubeExteriorBandC b (1/q) (η*g)
      ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ D z ∧
      m≤deriv A z ∧ m≤deriv D z ∧
      ∀ k:ℕ,k≤3→‖iteratedDeriv k A z‖≤B ∧ ‖iteratedDeriv k D z‖≤B)
    (hH:∀ z∈Icc z₀ z₁,ContDiffAt ℝ ∞ H z ∧
      ∀ k:ℕ,k≤2→‖iteratedDeriv k H z‖≤C)
    (h0:H z₀=0) (h1:H z₁=0) (hd0:deriv H z₀=0) (hd1:deriv H z₁=0):
    ‖∫ z in z₀..z₁,H z*wave (Λ*tubeHighOscPhase b q η g z U V θ-(n:ℝ)*θ)‖≤
      oscCost z₀ z₁ (min (1/4) (m/4)) B C/(1+Λ*(1+U+V))^2:=by
  let A:=tubeExteriorBandA b (1/q) (η*g)
  let D:=tubeExteriorBandC b (1/q) (η*g)
  let W:=1+U+V
  let d:=fun z=>(1-deriv A z*U-deriv D z*V)/W
  let u:=fun z=>(-deriv (deriv A) z*U-deriv (deriv D) z*V)/W
  let v:=fun z=>(-deriv (deriv (deriv A)) z*U-deriv (deriv (deriv D)) z*V)/W
  have hW:0<W:=by unfold W; positivity
  have hI:[[z₀,z₁]]=Icc z₀ z₁:=uIcc_of_le hz
  have hθ(z:ℝ)(hzz:z∈Icc z₀ z₁):
      HasDerivAt (fun w=>Λ*tubeHighOscPhase b q η g w U V θ-(n:ℝ)*θ)
        (Λ*W*d z) z:=by
    obtain ⟨ha,hc,_,_,_⟩:=hA z hzz
    have ha':HasDerivAt A (deriv A z) z:=(ha.differentiableAt (by simp)).hasDerivAt
    have hc':HasDerivAt D (deriv D z) z:=(hc.differentiableAt (by simp)).hasDerivAt
    have ht:=((((hasDerivAt_id z).sub (ha'.mul_const U)).sub
      (hc'.mul_const V)).add_const (q*η*g*Real.sqrt U*Real.sqrt V*Real.cos θ)).const_mul Λ
    convert ht.sub_const ((n:ℝ)*θ) using 1
    · rfl
    · unfold d
      field_simp [hW.ne']
  have hd(z:ℝ)(hzz:z∈Icc z₀ z₁):HasDerivAt d (u z) z:=by
    obtain ⟨ha,hc,_,_,_⟩:=hA z hzz
    have ha':=tube_exterior_deriv_hasDerivAt_dot ha
    have hc':=tube_exterior_deriv_hasDerivAt_dot hc
    convert (((hasDerivAt_const z (1:ℝ)).sub (ha'.mul_const U)).sub
      (hc'.mul_const V)).div_const W using 1 <;> simp only [u,A,D] <;> ring
  have hu(z:ℝ)(hzz:z∈Icc z₀ z₁):HasDerivAt u (v z) z:=by
    obtain ⟨ha,hc,_,_,_⟩:=hA z hzz
    have ha':=tube_exterior_deriv_hasDerivAt_dot (tube_exterior_smooth_deriv_dot ha)
    have hc':=tube_exterior_deriv_hasDerivAt_dot (tube_exterior_smooth_deriv_dot hc)
    convert (((ha'.neg.mul_const U).sub (hc'.mul_const V))).div_const W using 1 <;>
      simp [u,v] <;> ring
  have hv:ContinuousOn v (Icc z₀ z₁):=by
    intro z hz'
    obtain ⟨ha,hc,_,_,_⟩:=hA z hz'
    have ha':=tube_exterior_smooth_deriv_dot (tube_exterior_smooth_deriv_dot
      (tube_exterior_smooth_deriv_dot ha))
    have hc':=tube_exterior_smooth_deriv_dot (tube_exterior_smooth_deriv_dot
      (tube_exterior_smooth_deriv_dot hc))
    exact (((ha'.continuousAt.neg.mul continuousAt_const).sub
      (hc'.continuousAt.mul continuousAt_const)).div_const W).continuousWithinAt
  have hdb(z:ℝ)(hz':z∈Icc z₀ z₁):min (1/4) (m/4)≤|d z| ∧ |u z|≤B ∧ |v z|≤B:=by
    obtain ⟨ha,hc,ham,hcm,hJ⟩:=hA z hz'
    have hJ1:=hJ 1 (by norm_num)
    have hJ2:=hJ 2 (by norm_num)
    have hJ3:=hJ 3 (by norm_num)
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,Real.norm_eq_abs] at hJ1 hJ2 hJ3
    exact ⟨tube_exterior_slope_lower_dot hm hB hU hV ham hcm
      ((le_abs_self _).trans hJ1.1) ((le_abs_self _).trans hJ1.2) hE,
      tube_exterior_normalized_jet_bound_dot hU hV (zero_le_one.trans hB) hJ2.1 hJ2.2,
      tube_exterior_normalized_jet_bound_dot hU hV (zero_le_one.trans hB) hJ3.1 hJ3.2⟩
  have hh(z:ℝ)(hz':z∈Icc z₀ z₁):HasDerivAt H (deriv H z) z:=
    ((hH z hz').1.differentiableAt (by simp)).hasDerivAt
  have hh'(z:ℝ)(hz':z∈Icc z₀ z₁):HasDerivAt (deriv H) (deriv (deriv H) z) z:=
    tube_exterior_deriv_hasDerivAt_dot (hH z hz').1
  have hhc:ContinuousOn (deriv (deriv H)) (Icc z₀ z₁):=by
    intro z hz'
    exact (tube_exterior_smooth_deriv_dot (tube_exterior_smooth_deriv_dot
      (hH z hz').1)).continuousAt.continuousWithinAt
  have hhb(z:ℝ)(hz':z∈Icc z₀ z₁):‖H z‖≤C ∧ ‖deriv H z‖≤C*1 ∧
      ‖deriv (deriv H) z‖≤C*1^2:=by
    have hJ:=(hH z hz').2
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,one_pow,mul_one] using
      And.intro (hJ 0 (by norm_num)) (And.intro (hJ 1 (by norm_num)) (hJ 2 (by norm_num)))
  have h:=nonstationary (m:=min (1/4) (m/4)) (D:=B) (C:=C) (p:=1)
    (s:=Λ*W) (by positivity) (zero_le_one.trans hB) hC le_rfl
    (fun z hz'=>hθ z (hI ▸ hz')) (fun z hz'=>hd z (hI ▸ hz'))
    (fun z hz'=>hu z (hI ▸ hz')) (hI.symm ▸ hv) (fun z hz'=>hdb z (hI ▸ hz'))
    (fun z hz'=>hh z (hI ▸ hz')) (fun z hz'=>hh' z (hI ▸ hz'))
    (hI.symm ▸ hhc) h0 h1 hd0 hd1 (fun z hz'=>hhb z (hI ▸ hz'))
  simpa only [W,abs_of_pos (mul_pos hΛ hW),div_one] using h

#print axioms tube_exterior_line_jet_dot
#print axioms tube_exterior_smooth_deriv_dot
#print axioms tube_exterior_deriv_hasDerivAt_dot
#print axioms tube_exterior_band_slice_dot
#print axioms tube_exterior_band_jets_dot
#print axioms tube_exterior_slope_lower_dot
#print axioms tube_exterior_normalized_jet_bound_dot
#print axioms tube_exterior_time_twice_dot
end Wigner.Opposing.Tube
