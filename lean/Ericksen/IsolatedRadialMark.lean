import Ericksen.OutwardStateIndependence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero is outside the radial spectrum, with inverse given by minus the
resolvent at zero. This applies even when some spectral subspaces vanish. -/
def radialGeneratorEquiv (A : E →L[ℝ] E) (split : radialSplit A) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse A (-radialResolvent A 0)
    (fun v => by
      have h := (radial_resolvent_unique A split (k:=0) (by norm_num) (by norm_num) (by norm_num) (-(A v)) v).mp (by simp)
      simpa using h.symm)
    (fun u => by
      have h := radial_resolvent_solves A split (k:=0) (by norm_num) (by norm_num) (by norm_num) u
      simpa using h)

theorem radial_mark_isolated [CompleteSpace E] (A : E →L[ℝ] E) (split : radialSplit A)
    {R : E → E} (lin : HasStrictFDerivAt R A 0) (fix : R 0=0) :
    ∀ᶠ u in 𝓝 (0:E),R u=0 → u=0 := by
  let L := radialGeneratorEquiv A split
  have hd : HasStrictFDerivAt R L.toContinuousLinearMap 0 := lin
  let e := hd.toPartialHomeomorph R
  have src : 0∈e.source := hd.mem_toPartialHomeomorph_source
  filter_upwards [e.open_source.mem_nhds src] with u hu
  exact fun hr => e.injOn hu src (hr.trans fix.symm)

set_option maxHeartbeats 3000000 in
/-- The mixed stationary mark is locally the unique actual zero of the radial
field, including when the actual locus is singular. -/
theorem physical_radial_fixed_isolated {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    ∀ᶠ x in 𝓝[actualLocus d G H k l] o,stateField d G 0 x=0 → x=o := by
  let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  let R := chartField C (stateField d G 0)
  have split : radialSplit A := fun u => (physical_mixed_tangent_modes pos inj mem block mix rf zf u).2.2
  obtain ⟨ar,stationary,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  have field : HasStrictFDerivAt R A 0 := (ContinuousLinearMap.ext der : fderiv ℝ R 0=A) ▸ ar.hasStrictFDerivAt
  have shift : Tendsto (fun x => x-o) (𝓝 o) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 o)).sub_const o
  have coords := (C.project.continuous.tendsto' 0 0 (map_zero _)).comp shift
  have isolate := (coords.mono_left (nhdsWithin_le_nhds (s:=actualLocus d G H k l))).eventually (radial_mark_isolated A split field stationary)
  filter_upwards [isolate,projected_chart_actual (C:=C)] with x hu back
  intro fixed
  have rz : R (C.project (x-o))=0 := by change C.project (stateField d G 0 (chartParam C (C.project (x-o))))=0; rw [back,fixed,map_zero]
  have p := hu rz
  change C.project (x-o)=0 at p
  rw [p] at back
  exact back.symm.trans (tangent_chart_origin C)

omit [NormedSpace ℝ E] in
/-- Split the remaining physical input into realization of stationary moving
limits and radial stationarity of nearby actual axial-fixed states. -/
theorem isolate_realized_stationary_limits {S : Set E} {o : E} {z : ℝ → ℝ → E} {Z R : E → E}
    (realize : ∀ᶠ x in 𝓝 o,movingAxialLimit z x → Z x=0 → x∈S)
    (radial : ∀ᶠ x in 𝓝[S] o,Z x=0 → R x=0)
    (isol : ∀ᶠ x in 𝓝[S] o,R x=0 → x=o) : isolatedAxialLimits z Z o := by
  filter_upwards [realize,eventually_nhdsWithin_iff.mp radial,eventually_nhdsWithin_iff.mp isol] with x hx hr hi
  intro m hz
  have mem := hx m hz
  exact hi mem (hr mem hz)

end
end Ericksen.Plane.CylinderModes
