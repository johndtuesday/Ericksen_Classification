import Ericksen.SectionReciprocal

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- In the developed planar coordinates the Euclidean radius from the spiral
center is the exponential of the logarithmic radial coordinate. -/
theorem planar_center_radius (M L : ℝ) (z : P) :
    Real.sqrt ((planar M L z 0)^2+(planar M L z 1)^2)=Real.exp (z 0) := by
  let u:=M*z 1+L*z 0
  change Real.sqrt ((Real.exp (z 0)*Real.cos u)^2+(Real.exp (z 0)*Real.sin u)^2)=_
  rw [mul_pow,mul_pow,←mul_add,add_comm (Real.cos u^2),Real.sin_sq_add_cos_sq,mul_one,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- The original physical hypotheses give the H.1 phase and, on the same
subsequence, the measured reciprocal's scalar, gradient and Hessian limits
on every compact subdisk. The limiting radial factor is strictly positive. -/
theorem high_bracket_radial_profile (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d,
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ),0<ε →
    (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) → OneAngularBand g s t →
    ∀ plus minus : ℝ,(∀ n,forceSlope (placed (g n).chart) s (g n).chart.base.coords=plus) →
    (∀ n,forceSlope (inverseCoord (g n).chart) t (g n).point=minus) →
    ∃ q : AnalyticTranslationTangent box g s t,
      ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0,
      ∃ m : AlignedCylinder a.frame.chart q.u q.v,∃ D : SliceDisk q m.toMarkedCylinder,∃ i j k : Fin 3,
        let C:=phaseCylinder m s t D.radius (d j) (d k)
        let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
        d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧
        ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
          C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch ∧
          ∃ k₀ : ℝ,0<k₀ ∧ ∀ K : Set P,IsCompact K → K⊆C.inner.patch →
            ScalarC2Converges (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
              (fun z => k₀*Real.exp (z 0)) K := by
  obtain ⟨box,get⟩:=high_bracket_physical_phase d iso pos inj
  refine ⟨box,?_⟩
  intro g nz high s t ε B ep speeds push band plus minus sp tp
  obtain ⟨q,a,m,D,i,j,k,ax,left,right,large,φ,mono,e,unit,null,phase⟩:=
    get g nz high s t ε B ep speeds push band plus minus sp tp
  have ne : e≠0:=by intro h; rw [h,norm_zero] at unit; norm_num at unit
  exact ⟨q,a,m,D,i,j,k,ax,left,right,large,φ,mono,e,unit,null,phase,
    reciprocal_on_phase_subsequence m D nz high φ mono e ne phase⟩

end
end Ericksen.Plane
