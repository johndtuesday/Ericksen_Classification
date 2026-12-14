import Ericksen.FarCircleGeometry

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian AmbientGerm

/-- Dilation of two inverse germs agreeing at a physical point gives the same
inverse germ at the normalized point. -/
theorem dilation_inverse_agreement {F G : V → V} {y : V} {a : ℝ} (ha : a≠0)
    (agree : F=ᶠ[𝓝 y] G) :
    dilationConjugate a F=ᶠ[𝓝 (a⁻¹ • y)] dilationConjugate a G := by
  have ct : Tendsto (fun z:V=>a • z) (𝓝 (a⁻¹ • y)) (𝓝 y):=by
    simpa only [smul_inv_smul₀ ha] using
      (continuous_const.smul continuous_id : Continuous (fun z:V=>a • z)).continuousAt (x:=a⁻¹ • y) |>.tendsto
  exact (ct.eventually agree).mono (fun _ eq=>congrArg (a⁻¹ • ·) eq)

/-- A normalized exterior section has a continuous bracket reading and a
locally measured reciprocal. At each label these scalars use any specified
physical representative, with arbitrary principal-frame signs. -/
theorem exterior_scaled_readings {d r} (inj : Function.Injective d) (g : BasedFrame d)
    (s t : Generator 0) {q} (m : PhysicalMeridian t q g.point)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) (sec_ : ∀ x,(S x).base=x)
    (physical : ∀ x,PhysicallyRepresented g s t m (S x)) {a : ℝ} (pa : 0<a) :
    ∃ B R : Domain r → ℝ, Continuous B ∧ ∀ u h,ExteriorWitness g s t m S u h →
      B u=a*‖brackets h.state‖ ∧
      R=ᶠ[𝓝 u] fun v=>intrinsicReciprocal (dilationFrame h a pa.ne').chart
        (scaledScrew s a) (scaledScrew t a) (a⁻¹ • meridianMark m v) := by
  choose h ok using exterior_witness_exists g s t m S sec_ physical
  let B (v : Domain r):=a*‖brackets (h v).state‖
  let read (F : V → V) (y : V):=developedReciprocal (dilationConjugate a F)
    (scaledScrew s a) (scaledScrew t a) (a⁻¹ • y)
  obtain ⟨R,recip⟩:=local_reading_of_section S sec_ read (by
    intro F G y eq
    have e:=dilation_inverse_agreement pa.ne' eq
    simp only [read,developedReciprocal,e.self_of_nhds,e.fderiv_eq])
  have localB u f (hf : ExteriorWitness g s t m S u f) :
      B=ᶠ[𝓝 u] fun v=>a*intrinsicBracketNorm d (inverseStrain (inverseCoord f.chart)) (meridianMark m v):=by
    have near:=S.continuous.continuousAt (x:=u) |>.eventually
      ((graph_open _ isOpen_univ).mem_nhds hf.2.2.2.2)
    filter_upwards [near] with v hv
    have eq:=Germ.coe_eq.mp ((ok v).2.2.2.2.2.symm.trans hv.2)
    rw [sec_,←(ok v).1] at eq
    rw [←(ok v).1,(actual_intrinsic_bracket inj (h v) eq).2.1]
  refine ⟨B,R,continuous_iff_continuousAt.mpr (fun u=>?_),?_⟩
  · have ct:=(actual_intrinsic_bracket inj (h u) (H:=inverseCoord (h u).chart) EventuallyEq.rfl).2.2
    rw [(ok u).1] at ct
    exact (continuousAt_const.mul (ct.comp (meridianMark_continuous m r).continuousAt)).congr (localB u _ (ok u)).symm
  · intro u f hf
    constructor
    · have loc:=(localB u f hf).self_of_nhds
      change B u=a*intrinsicBracketNorm d (inverseStrain (inverseCoord f.chart)) (meridianMark m u) at loc
      rw [←hf.1,(actual_intrinsic_bracket inj f (H:=inverseCoord f.chart) EventuallyEq.rfl).2.1] at loc
      exact loc
    · exact recip u _ hf.2.2.2.2

end
end Ericksen.Plane.ScrewExterior
