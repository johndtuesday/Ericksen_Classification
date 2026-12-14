import Ericksen.RepeatedAxialBlock

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- The two possible listed families in the repeated-stretch case. The
listing retains the original mark and includes the determinant constraint. -/
def doubleListed (c : Chart) : Prop :=
  (∃ (M : Mat) (v : V) (hm : M.det=1), listedFamily c (.affine M v hm)) ∨
  ∃ (A M K E R : ℝ) (hA : 0<A) (hR : 0<R) (vol : A^2*M*E=1),
    listedFamily c (.logCylinder A M K E R hA hR vol)

/-- A constant material axis in the repeated eigenspace suffices for the
affine or F5 classification on a neighborhood of the original mark. -/
theorem double_listed_of_material_axis {c : Chart} (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ds : m≠s) {d : V} (unit : dot d d=1)
    (axis : ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧
      pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) : doubleListed c := by
  by_cases aff : ∃ (L : V →L[ℝ] V) (b : V),placed c =ᶠ[𝓝 c.base.coords] fun y=>L y+b
  · obtain ⟨L,b,h⟩:=aff
    exact Or.inl (Ericksen.OneTwist.net_affine_listed inc.1 h)
  · obtain ⟨b⟩:=repeated_transverse_block inc pm ds unit axis spec
    obtain ⟨a⟩:=angle_of_transverse_block b
    obtain ⟨e⟩:=coordinates_of_principal_angle a
    exact Or.inr (listed_of_principal_coordinates e (fun L k h=>aff ⟨L,k,h⟩))

/-- The two open-rank alternatives of Appendix C, with no external
regularity hypothesis. Only one physical spatial spectrum is supplied. -/
theorem physical_double_listed_open_rank (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    (rank : nonplanarProjector (pullMetric (placed c)) m s c.base.coords ∨
      ∀ᶠ y in 𝓝 c.base.coords,¬nonplanarProjector (pullMetric (placed c)) m s y) : doubleListed c := by
  have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
  have mat:=material_spectrum_of_current c _ pos spec
  obtain ⟨d,u,ax⟩ : ∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d := by
    rcases rank with h|h
    · exact (material_rank_one_axis_seeds c inc pm ps ds mat).self_of_nhds h
    · exact planar_axis_of_spacing ds (physical_material_double_spacing c inc pm ps ds mat) h
  exact double_listed_of_material_axis inc pm ds u ax mat

/-- The Appendix C family conclusion, including a possible rank-change
mark. The external B.18 input is analyticity of the placement at the
material base. No pressure, ruling, eigenframe, or fixed axis is supplied. -/
theorem physical_double_listed (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s]))
    (an : AnalyticAt ℝ (placed c) c.base.coords) : doubleListed c := by
  have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
  obtain ⟨d,u,ax⟩:=physical_material_double_axis c inc pm ps ds spec an
  exact double_listed_of_material_axis inc pm ds u ax (material_spectrum_of_current c _ pos spec)

end
end Ericksen.Repeated
