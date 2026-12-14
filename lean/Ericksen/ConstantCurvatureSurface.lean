import Ericksen.PointwiseSurfaceCurvatures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- At equal principal curvatures the pointwise measurements alone imply
the scalar Weingarten equation on the entire tangent plane, immersion
rank, and the unit-normal conditions. -/
theorem equal_surface_reading {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (equal : k 0=k 1) (h : SurfaceCurvatureReading X N k z) :
    Function.Injective (fderiv ℝ X z) ∧ fderiv ℝ N z=(-k 0) • fderiv ℝ X z ∧
      dot (N z) (N z)=1 ∧ ∀ t,dot (N z) (fderiv ℝ X z t)=0 := by
  obtain ⟨w,gr,sh⟩:=h
  let D:=fderiv ℝ X z
  let E:=fderiv ℝ N z
  let R : V→L[ℝ]P:=ContinuousLinearMap.pi (fun j=>axisForm (D (w j)))
  have col (i : Fin 2) : R.comp D (w i)=basisVector i := by
    ext j;change axisForm (D (w j)) (D (w i))=basisVector i j
    rw [axisForm_apply]
    fin_cases i <;> fin_cases j <;> first
      | simpa [basisVector,measuredSurfaceFrame,D] using gr 0 0
      | simpa [basisVector,measuredSurfaceFrame,D] using gr 0 1
      | simpa [basisVector,measuredSurfaceFrame,D] using gr 1 0
      | simpa [basisVector,measuredSurfaceFrame,D] using gr 1 1
  obtain ⟨A,eq⟩:=planar_dual_equiv (R.comp D) w col
  have inj : Function.Injective (R.comp D) := eq ▸ A.injective
  have span (t : P) : ∃ a b : ℝ,t=a • w 0+b • w 1 := by
    let q:=R.comp D t
    refine ⟨q 0,q 1,inj ?_⟩
    rw [map_add,map_smul,map_smul,col,col]
    change q=q 0 • basisVector 0+q 1 • basisVector 1
    ext i;fin_cases i <;> simp [basisVector]
  refine ⟨fun _ _ h=>inj (congrArg R h),?_,by simpa [measuredSurfaceFrame] using gr 2 2,?_⟩
  · apply ContinuousLinearMap.ext;intro t
    obtain ⟨a,b,ht⟩:=span t
    change E t=(-k 0) • D t
    have sh0 : E (w 0)=(-k 0) • D (w 0):=sh 0
    have sh1 : E (w 1)=(-k 0) • D (w 1):=equal ▸ sh 1
    rw [ht,map_add,map_add,map_smul,map_smul,map_smul,map_smul,sh0,sh1,smul_add,smul_comm a,smul_comm b]
  · intro t
    have n0 : dot (N z) (D (w 0))=0 := by simpa [measuredSurfaceFrame,D] using gr 2 0
    have n1 : dot (N z) (D (w 1))=0 := by simpa [measuredSurfaceFrame,D] using gr 2 1
    obtain ⟨a,b,ht⟩:=span t
    change axisForm (N z) (D t)=0
    rw [ht,map_add,map_smul,map_smul,map_add,map_smul,map_smul,axisForm_apply,axisForm_apply,n0,n1,smul_zero,smul_zero,add_zero]

/-- A C¹ immersion with two equal constant principal readings is locally
a relatively open subset of a plane or of a sphere of radius 1/|k|.
The original parameters may be arbitrary; immersion rank is derived. -/
theorem pointwise_curvatures_umbilic_image {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (sx : ContDiffAt ℝ 1 X z) (sn : ContDiffAt ℝ 1 N z) (equal : k 0=k 1)
    (data : ∀ᶠ y in 𝓝 z,SurfaceCurvatureReading X N k y) :
    (k 0=0 → (∀ᶠ u in 𝓝 z,dot (N z) (X u)=dot (N z) (X z)) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),dot (N z) y=dot (N z) (X z) → ∃ u∈U,X u=y) ∧
    (k 0≠0 → ∃ C : V,(∀ᶠ u in 𝓝 z,surfaceRadiusSquared C 0 (X u)=(k 0)⁻¹^2) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),surfaceRadiusSquared C 0 y=(k 0)⁻¹^2 → ∃ u∈U,X u=y) := by
  have facts:=data.mono (fun _ h=>equal_surface_reading equal h)
  apply umbilic_immersion_open_image sx facts.self_of_nhds.1 _ (facts.mono fun _ h=>h.2.2)
  filter_upwards [facts,sx.eventually (by decide),sn.eventually (by decide)] with y h dx dn
  exact ⟨dx.differentiableAt le_rfl,dn.differentiableAt le_rfl,h.2.1⟩

end
end Ericksen.Variable
