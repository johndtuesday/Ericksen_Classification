import Ericksen.FiniteNeoHookeanReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- On an open material set where the placement is analytic with unit
volume, the original placement and its original inverse supply a project
chart. The source is exactly that set and the target is its image. -/
theorem finite_analytic_chart (e : PartialHomeomorph V V) {x : V} {U : Set V}
    (op : IsOpen U) (mem : x∈U) (sub : U⊆e.source) (an : AnalyticOnNhd ℝ (e : V→V) U)
    (vol : ∀ z∈U,(chartJac e z).det=1) :
    ∃ c : Chart, c.base.coords=x ∧ c.source=U ∧ c.target=e '' U ∧
      placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ isochoric c := by
  have det (z) (hz : z∈U) : (Cartesian.jac (e : V→V) z).det=1 := by
    rw [←chartJac_eq (an z hz).differentiableAt]; exact vol z hz
  let c : Chart := {
    source:=U,target:=e '' U,openSource:=op,openTarget:=e.isOpen_image_of_subset_source op sub
    base:=⟨x⟩,hasBase:=mem,place:=fun z=>⟨e z.coords⟩,inverse:=fun y=>⟨e.symm y.coords⟩
    mapsTo:=fun z hz=>⟨z,hz,rfl⟩
    inverseMapsTo:=by rintro _ ⟨z,hz,rfl⟩; simpa only [e.left_inv (sub hz)] using hz
    leftInv:=fun z hz=>congrArg Material.mk (e.left_inv (sub hz))
    rightInv:=by rintro _ ⟨z,hz,rfl⟩;exact congrArg Current.mk (e.right_inv (e.map_source (sub hz)))
    smooth:=fun z hz=>(an z hz).contDiffAt.contDiffWithinAt
    smoothInverse:=by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨i,eq⟩:=finite_derivative_equiv (an z hz).differentiableAt (vol z hz ▸ one_ne_zero)
      exact (e.analyticAt_symm' (sub hz) (an z hz) eq).contDiffAt.contDiffWithinAt
    oriented:=fun z hz=>show 0<(Cartesian.jac (e : V→V) z).det from det z hz ▸ zero_lt_one }
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,U,op,mem,Subset.rfl,det⟩

/-- The local C³ neo-Hookean germ becomes a smooth chart after applying
the external B.18 implication. Its coordinate functions are literally
the supplied physical placement and inverse. -/
theorem finite_chart_from_pressure (interior : mixedInteriorRegularity) (e : PartialHomeomorph V V)
    {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac e y).det=1) {p : V→ℝ}
    (bal : pressureBalances (finiteSpatialStrain e) p (e x)) :
    ∃ c : Chart,c.base.coords=x ∧ placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ isochoric c := by
  have a:=(finite_neo_hookean_analytic interior e hx sf vol bal).1
  obtain ⟨U,sub,op,h⟩:=mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hx) (a.eventually_analyticAt.and vol))
  obtain ⟨c,b,_,_,f,g,d⟩:=finite_analytic_chart e op h (fun _ z=>(sub z).1)
    (fun _ z=>(sub z).2.1) (fun _ z=>(sub z).2.2)
  exact ⟨c,b,f,g,d⟩

/-- The constitutive tensor computed directly from a left strain.
The factor two and signed adjugate are those in the archived stress. -/
def strainElastic (B : V→Mat) (W : Pair→ℝ) (y : V) : Mat :=
  let d:=fderiv ℝ W (tracePair (B y))
  (2*d (basisVector 0)) • B y - (2*d (basisVector 1)) • (B y).adjugate

/-- Transferring to an analytic chart preserves the physical left
strain and the constitutive stress for every energy, pointwise. -/
theorem chart_strain_transfer {c : Chart} {e : PartialHomeomorph V V} (f : placed c=(e : V→V))
    (g : inverseCoord c=(e.symm : V→V)) :
    spatialB c=finiteSpatialStrain e ∧ ∀ W,elastic c W=strainElastic (finiteSpatialStrain e) W := by
  have same : spatialB c=finiteSpatialStrain e := by
    funext y
    change Cartesian.jac (placed c) (inverseCoord c y)*(Cartesian.jac (placed c) (inverseCoord c y)).transpose = _
    rw [f,g];rfl
  refine ⟨same,fun W=>?_⟩
  change strainElastic (spatialB c) W=strainElastic _ W
  rw [same]

end
end Ericksen.Variable
