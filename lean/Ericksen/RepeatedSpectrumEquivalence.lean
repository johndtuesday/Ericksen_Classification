import Ericksen.DoubleStretchClassification
import Ericksen.Sufficiency

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- At a triple constant squared stretch the actual spatial spectrum and
isochoricity force agreement with a listed unit-determinant affine map. -/
theorem triple_stretch_affine (c : Chart) (iso : isochoric c) {m : ℝ} (pm : 0<m)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,m])) :
    ∃ (M : Mat) (v : V) (hm : M.det=1),listedFamily c (.affine M v hm) := by
  have pos (i : Fin 3) : 0<(![m,m,m] : V) i:=by fin_cases i <;> exact pm
  have g:=material_spectrum_of_current c _ pos spec
  have fixed : pullMetric (placed c) =ᶠ[𝓝 c.base.coords] fun _=>m • (1:Mat):=by
    filter_upwards [g] with y ⟨U,unit,h⟩
    have eq : diagonal (![m,m,m] : V)=m • (1:Mat):=by ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,Matrix.one_apply]
    rw [h,BlockStress.conjugate,eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,mul_eq_one_comm.mp unit]
  obtain ⟨M,b,_,N,op,inside,_,agree⟩:=affine_of_constant_gram c fixed
  exact Ericksen.OneTwist.net_affine_listed iso (A:=Ericksen.OrbitPair.SourcePose.linear M) (b:=b)
    (Filter.mem_of_superset (op.mem_nhds inside) agree)

/-- The repeated-spectrum alternatives give the original unqualified
listed-family predicate at the very same chart and base point. -/
theorem listed_of_double_listed {c : Chart} (h : doubleListed c) : listed c := by
  apply (listed_iff_exists_family c).mpr
  rcases h with ⟨_,_,_,g⟩|⟨_,_,_,_,_,_,_,_,g⟩ <;> exact ⟨_,g⟩

/-- Theorem 10.1 restricted to a fixed positive spectrum with a repeated
eigenvalue, including the triple case. Necessity and sufficiency concern
the same local placement and the physical universal equilibrium predicate. -/
theorem repeated_spectrum_equivalence (c : Chart) {m s : ℝ} (pm : 0<m) (ps : 0<s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    incompressible c ↔ doubleListed c := by
  constructor
  · intro inc
    by_cases h : m=s
    · subst s;exact Or.inl (triple_stretch_affine c inc.1 pm spec)
    · exact double_stretch_classification c inc pm ps h spec
  · intro h;exact sufficiency_proved c (listed_of_double_listed h)

end
end Ericksen.Repeated
