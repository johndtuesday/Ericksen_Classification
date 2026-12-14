import Ericksen.MeridianJetCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- A source rotation obeys its cubic equation on every Cartesian vector. -/
theorem spin_cube (s : Generator 0) (v : V) :
    s.rotation (s.rotation (s.rotation v)) = (-dot s.spin s.spin) • s.rotation v := by
  simp only [s.rotation_eq_cross]
  funext j; fin_cases j <;> simp [crossProduct,dot,Fin.sum_univ_three] <;> ring

/-- Under radial and signed axial displacement, centripetal acceleration
scales by exactly the ratio of radii. This identity also allows axial pitch. -/
theorem slice_acceleration {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P)
    (nr : y 0≠0) (spin : dot s.spin s.spin≠0) :
    s.rotation (s.field (sourceMeridianSlice f s y q)) =
      (q 0/y 0) • s.rotation (s.field f.chart.base.coords) := by
  let x := f.chart.base.coords
  let σ := signedRulerVolume (radiusRulers f (y 0) 0).2.2.1
  let G := dot s.spin s.spin
  have fixed : s.rotation s.spin=0 := by rw [s.rotation_eq_cross,cross_self]
  have inc (v : V) : s.field (x+v)=s.field x+s.rotation v := by
    simp [Generator.field]; abel
  dsimp only [sourceMeridianSlice]
  change s.rotation (s.field (x+_))=_
  rw [inc,Fin.sum_univ_two]
  simp only [sourceMeridianDirection,if_pos rfl,ite_true,show (1:Fin 2)≠0 by decide,if_false,
    map_add,map_smul,fixed,smul_zero,map_zero,add_zero,spin_cube,smul_smul]
  change s.rotation (s.field x)+(_ : ℝ) • s.rotation (s.field x)=_
  rw [←one_smul ℝ (s.rotation (s.field x))] at ⊢
  simp only [smul_smul,mul_one,←add_smul]
  congr 1
  field_simp [nr,spin]; ring

/-- Both physical meridian directions agree after rebasing, when the signed
orientation of the material ruler agrees. -/
theorem directions_at_slice {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P)
    (ny : y 0≠0) (nq : q 0≠0) (spin : dot s.spin s.spin≠0) (σ : ℝ) (i : Fin 2) :
    sourceMeridianDirection s (sourceMeridianSlice f s y q) (q 0) σ i =
      sourceMeridianDirection s f.chart.base.coords (y 0) σ i := by
  fin_cases i
  · simp only [sourceMeridianDirection,if_pos rfl,map_smul,slice_acceleration f s y q ny spin,smul_smul]
    congr 1; field_simp [ny,nq]
  · rfl

/-- Recenter an affine physical slice at another positive radius. Once the signed
orientation and mark agree, the entire affine parametrizations agree. -/
theorem recentered_slice {d : V} (f g : BasedFrame d) (s : Generator 0) (y q : P)
    (ny : y 0≠0) (nq : q 0≠0) (spin : dot s.spin s.spin≠0)
    (mark : g.chart.base.coords=sourceMeridianSlice f s y q)
    (orientation : signedRulerVolume (radiusRulers g (q 0) 0).2.2.1 =
      signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) :
    sourceMeridianSlice g s q=sourceMeridianSlice f s y := by
  let dir := sourceMeridianDirection s f.chart.base.coords (y 0)
    (signedRulerVolume (radiusRulers f (y 0) 0).2.2.1)
  funext z
  dsimp only [sourceMeridianSlice]
  rw [mark,orientation]
  simp_rw [directions_at_slice f s y q ny nq spin]
  change (f.chart.base.coords + ∑ i,(q i-y i) • dir i) + (∑ i,(z i-q i) • dir i) =
    f.chart.base.coords+∑ i,(z i-y i) • dir i
  rw [add_assoc,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←add_smul]; congr 1; ring

end
end Ericksen.Plane.CylinderModes
