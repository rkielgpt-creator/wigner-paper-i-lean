module
public import FixedCountNormal
public import Oriented
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
@[expose] public section
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory
open scoped SchwartzMap

/-- The physical L² class has a Schwartz representative. -/
def IsSchwartzWave {d : ℕ} (F : PhysicalH d) : Prop :=
  ∃ u : 𝓢(Vec d,ℂ), u.toLp 2 (volume : Measure (Vec d)) = F
end Flandrin.FixedCount
