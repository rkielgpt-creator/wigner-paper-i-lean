module
public import FixedSchwartzWave
@[expose] public section
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Complex
open scoped SchwartzMap
variable {d : ℕ} {F : PhysicalH d}

theorem IsSchwartzWave.position (h : IsSchwartzWave F) (b : Vec d) :
    IsSchwartzWave (posUnit b F) := by
  obtain ⟨f,rfl⟩ := h
  have hg : Function.HasTemperateGrowth (fun x => b + x) := by fun_prop
  let g : 𝓢(Vec d,ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ hg
    (isometry_add_left b).antilipschitzWith f
  refine ⟨g, Lp.ext ?_⟩
  change ⇑(g.toLp 2 volume) =ᵐ[volume] ⇑(posShift b (f.toLp 2 volume))
  filter_upwards [g.coeFn_toLp (p:=2) (by norm_num) volume,
    posShift_ae b (f.toLp 2 volume), (measurePreserving_add_left volume b).quasiMeasurePreserving.ae
      (f.coeFn_toLp (p:=2) (by norm_num) volume)] with x hx hy hz
  rw [hx,hy,hz]
  rfl

theorem IsSchwartzWave.spatial (h : IsSchwartzWave F) (A : Vec d ≃ₗ[ℝ] Vec d) :
    IsSchwartzWave (spatialUnitary A F) := by
  obtain ⟨f,rfl⟩ := h
  let g : 𝓢(Vec d,ℂ) := (Real.sqrt (jacSpace A) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f
  refine ⟨g, Lp.ext ?_⟩
  change ⇑(g.toLp 2 volume) =ᵐ[volume] ⇑(spatialVec A (f.toLp 2 volume))
  filter_upwards [g.coeFn_toLp (p:=2) (by norm_num) volume,
    spatialVec_ae A (f.toLp 2 volume), (spatial_nonsingular A).ae
      (f.coeFn_toLp (p:=2) (by norm_num) volume)] with x hx hy hz
  rw [hx,hy,rawSpatial,hz]
  rfl

theorem IsSchwartzWave.chirp (h : IsSchwartzWave F) (B : Fin d → Fin d → ℝ) :
    IsSchwartzWave (chirpUnitary B F) := by
  obtain ⟨f,rfl⟩ := h
  have he (i : Fin d) : Function.HasTemperateGrowth (fun x : Vec d => x i) :=
    (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasTemperateGrowth
  have hq : Function.HasTemperateGrowth (fun x => qB B x / 2) := by
    simp only [qB,div_eq_mul_inv]
    have hc (a : ℝ) : Function.HasTemperateGrowth (fun _ : Vec d => a) := by fun_prop
    have hm (i j : Fin d) : Function.HasTemperateGrowth (fun x : Vec d => B i j * x i * x j) :=
      ((hc (B i j)).mul (he i)).mul (he j)
    exact (Function.HasTemperateGrowth.sum (s:=Finset.univ) (fun i _ =>
      Function.HasTemperateGrowth.sum (s:=Finset.univ) (fun j _ => hm i j))).mul
      (hc (2:ℝ)⁻¹)
  have hh : Function.HasTemperateGrowth (fun x => phI (qB B x / 2)) := by
    simp only [phI,mul_comm I]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp hq
  let g : 𝓢(Vec d,ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x => phI (qB B x / 2)) f
  refine ⟨g, Lp.ext ?_⟩
  change ⇑(g.toLp 2 volume) =ᵐ[volume] ⇑(chirpVec B (f.toLp 2 volume))
  filter_upwards [g.coeFn_toLp (p:=2) (by norm_num) volume, chirp_ae B (f.toLp 2 volume),
    f.coeFn_toLp (p:=2) (by norm_num) volume] with x hx hy hz
  rw [hx,hy,rawChirp,hz]
  exact SchwartzMap.smulLeftCLM_apply_apply hh f x

#print axioms IsSchwartzWave.chirp
#print axioms IsSchwartzWave.spatial
#print axioms IsSchwartzWave.position
end Flandrin.FixedCount
