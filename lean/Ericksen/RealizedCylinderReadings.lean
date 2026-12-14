import Ericksen.MarkedCylinderPressureReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The signed components of a measured Cartesian vector are uniquely read by
dotting with the specified unit ruler, and their squared sum is its squared length. -/
theorem measured_ruler_readback (A : Fin 3 → V) (unit : gram A (fun _ => 1)) (u v : V)
    (expansion : v=∑ i,u i • A i) :
    (∀ i,dotProduct v (A i)=u i) ∧ dotProduct v v=squareSum u := by
  have read (i : Fin 3) : dotProduct v (A i)=u i := by
    rw [expansion]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_one,dotProduct] using dot_combination unit u i
  exact ⟨read,by simpa only [read,squareSum] using (unit_ruler_square_sum A unit v).symm⟩

/-- A realized angular cylinder from the compact-dimension argument gives a
unit-radius witness with the same normalized state, spins and both pressures. -/
theorem angular_cylinder_is_witness {d : V} {s t : Generator 0} {k l : ℝ} {z : Vec 17 × V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) (nt : t.spin≠0)
    (speed : squareSum z.2=dot s.spin s.spin) (realized : realizedAngularCylinder d s t k l z) :
    cylinderWitnessMark d (dot s.spin s.spin) (dot t.spin t.spin) k l (realAugmentedPoint z) := by
  obtain ⟨f,a,b,state,_,mat,ar,br,ap,bp,_,_,value,push,ks,ls,model⟩ := realized
  have sa : a.spin=s.spin := by simp only [Generator.spin,ar]
  have tb : b.spin=t.spin := by simp only [Generator.spin,br]
  let A := (radiusRulers f 1 0).2.2.1
  have gramA := (radius_ruler_mark f one_pos pos inj).2.1.2.2.1
  have v : a.field f.chart.base.coords=∑ i,z.2 i • A i := mat ▸ value
  have pair := measured_ruler_readback A gramA _ _ v
  have orig := measured_ruler_readback A gramA _ _ (chart_velocity_material_value f a b 1 one_pos pos inj push)
  have read : z.2=chartMeridianVelocity f b f.point := funext fun i => (pair.1 i).symm.trans (orig.1 i)
  refine ⟨f,a,b,1,one_pos,sa ▸ ns,tb ▸ nt,by rw [sa],by rw [tb],ap,bp,push,?_,ks,ls,?_,model⟩
  · simpa only [one_pow,one_mul] using pair.2.trans speed
  · change Sum.elim z.1 z.2=Sum.elim (dilation 1 f.state) _
    rw [←state,read,show dilation 1 f.state=f.state by ext i; simp [dilation]]
    simp only [div_one]

/-- A single realized normalized cylinder in the compact closure suffices for
the entire measured meridian, without an assumed stationary reading at the limit. -/
theorem compact_meridian_cylinder_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (slope : k≠0 ∨ l≠0) {j r₀ : ℝ} (pr : 0<r₀)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (seed : z j r₀∈actualLocus d G H k l)
    (compact : IsCompact (meridianStateClosure z)) {o} (lim : o∈meridianStateClosure z)
    (witness : cylinderWitnessMark d G H k l o)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) :=
  compact_meridian_from_cylinder_readings physical_cylinder_stationary_readings pos inj slope pr z seed compact lim witness rad ax

/-- At nonzero pressure, a cylinder witness in any representative transfers
to this specified germ with the same normalized mark through its radial kernel. -/
theorem cylinder_of_same_readings {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {r : ℝ} (pr : 0<r)
    (ns : s.spin≠0) (nt : t.spin≠0) (sp : dot s.spin s.translation=0) (tp : dot t.spin t.translation=0)
    (push : forwardMatch f s t) (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin)
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    {H k l} (witness : cylinderWitnessMark d (dot s.spin s.spin) H k l (normMark f t r)) :
    Nonempty (MarkedCylinder f.chart) :=
  meridian_pencil_cylinder f pos inj s t pr.ne' (G:=dot s.spin s.spin) 0 ns nt sp tp
    (measured_rotation_off_axis s _ pr.ne' ns rad) push slope
    (fun j => by rw [cylinder_witness_zero pos inj witness]; simp)

end
end Ericksen.Plane.CylinderModes
