import Ericksen.PressureRadialJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Matrix

/-- The six ordinary radial jets of a symmetric measured strain. Only its
two axial shear entries can have a nonzero first derivative at a growing mode. -/
structure PressureGramJet (C : ℝ → Mat) (m n h δ W V X Y T Z : ℝ) : Prop where
  symmetric : ∀ r,(C r).transpose=C r
  rr : PressureRadialJet (fun r => C r 0 0) m 0 X
  tt : PressureRadialJet (fun r => C r 1 1) n 0 Y
  rt : PressureRadialJet (fun r => C r 0 1) h 0 T
  zz : PressureRadialJet (fun r => C r 2 2) δ 0 Z
  rz : ∃ B,PressureRadialJet (fun r => C r 0 2) 0 W B
  tz : ∃ B,PressureRadialJet (fun r => C r 1 2) 0 V B

/-- The quadratic radial coefficient of the characteristic determinant at a
fixed spectral parameter. Higher shear corrections drop out. -/
def pressurePencilCoeff (m n h δ W V X Y T Z μ : ℝ) :=
  X*(n-μ)*(δ-μ)+(m-μ)*(Y*(δ-μ)+(n-μ)*Z-V^2)-2*h*(δ-μ)*T-h^2*Z+2*h*W*V-(n-μ)*W^2

/-- Expand the actual three-by-three determinant through order two about a
mixed block, retaining the radial-axial and angular-axial coupling. -/
theorem pressure_pencil_jet {C : ℝ → Mat} {m n h δ W V X Y T Z : ℝ}
    (j : PressureGramJet C m n h δ W V X Y T Z) (μ : ℝ) :
    PressureRadialJet (fun r => (C r-μ • (1:Mat)).det)
      (((m-μ)*(n-μ)-h^2)*(δ-μ)) 0 (pressurePencilCoeff m n h δ W V X Y T Z μ) := by
  obtain ⟨_,rz⟩ := j.rz
  obtain ⟨_,tz⟩ := j.tz
  let rr := pressure_jet_sub j.rr (pressure_jet_const μ)
  let tt := pressure_jet_sub j.tt (pressure_jet_const μ)
  let zz := pressure_jet_sub j.zz (pressure_jet_const μ)
  have eq := pressure_jet_add (pressure_jet_sub (pressure_jet_mul rr
    (pressure_jet_sub (pressure_jet_mul tt zz) (pressure_jet_mul tz tz))) (pressure_jet_mul j.rt
    (pressure_jet_sub (pressure_jet_mul j.rt zz) (pressure_jet_mul tz rz)))) (pressure_jet_mul rz
    (pressure_jet_sub (pressure_jet_mul j.rt tz) (pressure_jet_mul tt rz)))
  convert eq using 1
  · funext r
    have sym (i k : Fin 3) : C r k i=C r i k := congrArg (fun M : Mat => M i k) (j.symmetric r)
    simp [det_fin_three,Matrix.one_apply,sym 0 1,sym 0 2,sym 1 2]
    ring
  all_goals try unfold pressurePencilCoeff
  all_goals ring

/-- Constancy of the measured characteristic determinant forces its actual
quadratic coefficient to vanish at every spectral parameter. -/
theorem pressure_pencil_constraints {C : ℝ → Mat} {m n h δ W V X Y T Z : ℝ}
    (j : PressureGramJet C m n h δ W V X Y T Z)
    (fixed : ∀ μ : ℝ,∃ c : ℝ,∀ᶠ r in 𝓝[>] (0:ℝ),(C r-μ • (1:Mat)).det=c) :
    (∀ μ,pressurePencilCoeff m n h δ W V X Y T Z μ=0) ∧ X+Y+Z=0 := by
  have all (μ : ℝ) : pressurePencilCoeff m n h δ W V X Y T Z μ=0 := by
    obtain ⟨c,h⟩ := fixed μ
    exact (pressure_jet_unique (pressure_pencil_jet j μ) (pressure_jet_const c) h).2.2
  refine ⟨all,?_⟩
  have left := all (-1); have right := all 1; have mid := all 0
  unfold pressurePencilCoeff at left right mid
  linear_combination (left+right)/2-mid

end
end Ericksen.Plane.CylinderModes
