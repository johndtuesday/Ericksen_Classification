import Ericksen.PolarColumnDivergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Under symmetry at the mark, the exact angular pressure law contains the difference
between the row and column divergences, projected onto the angular unit vector. -/
theorem polar_pressure_with_defect (S : V→Mat) (p : V→ℝ) (u φ z : ℝ)
    (ds : DifferentiableAt ℝ S (cyl u φ z)) (sym : (S (cyl u φ z)).transpose=S (cyl u φ z))
    (dp : DifferentiableAt ℝ p (cyl u φ z))
    (bal : ∀ v,fderiv ℝ p (cyl u φ z) v=dot (divergence S (cyl u φ z)) v) :
    let x:=cyl u φ z;let et:=tubeAngularUnit φ
    let E:=dot (divergence S x) et-dot (divergence (fun y=>(S y).transpose) x) et
    HasDerivAt (fun t=>p (cyl u t z)-polarColumnReadings S u t z 1)
      (u*deriv (fun r=>polarColumnReadings S r φ z 0) u+2*polarColumnReadings S u φ z 0+
        u*deriv (fun s=>polarColumnReadings S u φ s 2) z+u*E) φ := by
  intro x et E
  let R:=tubeRadialUnit φ
  obtain ⟨ar,jt,hz⟩:=polar_column_reading_partials S u φ z ds
  have pressure:=dp.hasFDerivAt.comp_hasDerivAt φ (cylindrical_path_rates u φ z).2.1
  have same : dot et ((S x).mulVec R)=dot R ((S x).mulVec et):=by
    change dotProduct et _=dotProduct R _
    rw [dotProduct_mulVec,←mulVec_transpose,sym,dotProduct_comm]
  apply (pressure.sub jt).congr_deriv
  rw [map_smul,smul_eq_mul,bal,ar.deriv,hz.deriv]
  dsimp only [E]
  rw [polar_column_divergence S x φ ds]
  change _=u*_+2*dot R ((S x).mulVec et)+u*_+u*(_-_)
  change u*dot (divergence S x) et-(u*_-_-dot et ((S x).mulVec R))=_
  rw [same];ring

/-- At positive radius with symmetric value, the manuscript's pressure law holds exactly
when the angular component of the divergence of the antisymmetric part vanishes. -/
theorem polar_pressure_law_iff (S : V→Mat) (p : V→ℝ) (u φ z : ℝ) (pu : 0<u)
    (ds : DifferentiableAt ℝ S (cyl u φ z)) (sym : (S (cyl u φ z)).transpose=S (cyl u φ z))
    (dp : DifferentiableAt ℝ p (cyl u φ z))
    (bal : ∀ v,fderiv ℝ p (cyl u φ z) v=dot (divergence S (cyl u φ z)) v) :
    HasDerivAt (fun t=>p (cyl u t z)-polarColumnReadings S u t z 1)
      (u*deriv (fun r=>polarColumnReadings S r φ z 0) u+2*polarColumnReadings S u φ z 0+
        u*deriv (fun s=>polarColumnReadings S u φ s 2) z) φ ↔
    dot (divergence S (cyl u φ z)) (tubeAngularUnit φ)=dot (divergence (fun y=>(S y).transpose) (cyl u φ z)) (tubeAngularUnit φ) := by
  have rate:=polar_pressure_with_defect S p u φ z ds sym dp bal
  constructor
  · intro h
    have eq:=rate.unique h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp eq)).resolve_left pu.ne')
  · intro eq;simpa only [eq,sub_self,mul_zero,add_zero] using rate

/-- The Cartesian cylindrical pressure law for a stress symmetric as a germ. This
applies to principal projectors, including when a signed director changes between charts. -/
theorem cartesian_polar_pressure_law :
∀ (S : V→Mat) (p : V→ℝ) (u φ z : ℝ),0<u →
    let x:=cyl u φ z
    let er:=fun t : ℝ=>cyl 1 t 0
    let et:=fun t : ℝ=>(![-Real.sin t,Real.cos t,0] : V)
    let ez:=basisVector 2
    let A:=fun r t s=>dot (er t) ((S (cyl r t s)).mulVec (et t))
    let J:=fun r t s=>dot (et t) ((S (cyl r t s)).mulVec (et t))
    let H:=fun r t s=>dot ez ((S (cyl r t s)).mulVec (et t))
    DifferentiableAt ℝ S x → (∀ᶠ y in 𝓝 x,(S y).transpose=S y) → DifferentiableAt ℝ p x →
    (∀ v,fderiv ℝ p x v=dot (divergence S x) v) →
    HasDerivAt (fun t=>p (cyl u t z)-J u t z)
      (u*deriv (fun r=>A r φ z) u+2*A u φ z+u*deriv (fun s=>H u φ s) z) φ := by
  intro S p u φ z pu x er et ez A J H ds sy dp bal
  apply (polar_pressure_law_iff S p u φ z pu ds sy.self_of_nhds dp bal).2
  rw [(stress_div_germ sy).self_of_nhds]

end
end Ericksen.Plane.Dilation
