import Ericksen.ExteriorPhysicalSection

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- The constant-spectrum interpolation polynomial evaluated on a Cartesian strain. -/
def principalProjector (d : V) (B : Mat) (i : Fin 3) : Mat :=
  let j:=Spectrum.nextIndex i
  let k:=Spectrum.lastIndex i
  let L:=(d i-d j)*(d i-d k)
  (d i/L) • B + (1/L) • B.adjugate + (-(d i*(d j+d k))/L) • (1:Mat)

theorem principalProjector_chart (c : Chart) (d : V) (i : Fin 3) (y : V) :
    principalProjector d (spatialB c y) i=Spectrum.projector c d i y := rfl

/-- All three ordered eigenlines extend as a continuous field of Cartesian
orthogonal projectors. Their local realizations carry both prescribed slopes. -/
theorem physical_principal_lines {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius) :
    ∃ E : C(Domain r,Fin 3 → Mat),
      (∀ᶠ u in 𝓝 (meridianBase m base),∀ i,E u i=BlockStress.conjugate (g.axes (meridianMark m u)) (diagonal (basisVector i))) ∧
      ∀ x : Domain r,∃ h : BasedFrame d,h.point=meridianMark m x ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
        ∀ᶠ u in 𝓝 x,∀ i,E u i=BlockStress.conjugate (h.axes (meridianMark m u)) (diagonal (basisVector i)) := by
  obtain ⟨f,atBase,reps⟩:=physical_inverse_and_strain iso pos inj g s t spin axis push m hr base
  let E (u : Domain r) (i : Fin 3):=principalProjector d (f u).2 i
  have read_ (x : Domain r) (h : BasedFrame d) (pt : h.point=meridianMark m x)
      (agree : f=ᶠ[𝓝 x] fun u=>(inverseCoord h.chart (meridianMark m u),spatialB h.chart (meridianMark m u))) :
      ∀ᶠ u in 𝓝 x,∀ i,E u i=BlockStress.conjugate (h.axes (meridianMark m u)) (diagonal (basisVector i)) := by
    have frame:=h.frame
    change ∀ᶠ y in 𝓝 h.point,_ at frame
    rw [pt] at frame
    filter_upwards [agree,(meridianMark_continuous m r).continuousAt.eventually frame] with u hu hf
    intro i
    change principalProjector d (f u).2 i=_
    rw [hu,principalProjector_chart]
    exact Spectrum.projector_eq _ _ inj _ _ _ hf.2.1 hf.2.2.1
  have cont : Continuous E:=by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨h,pt,_,_,_,agree⟩:=reps x
    have same:=read_ x h pt agree
    have entries (a i) : ContinuousAt (fun u : Domain r=>h.axes (meridianMark m u) a i) x:=by
      have reg:=h.frame.self_of_nhds.2.2.2 a i
      have cr : ContinuousAt (fun y=>h.axes y a i) h.point:=reg.continuousAt
      rw [pt] at cr
      exact cr.comp (meridianMark_continuous m r).continuousAt
    have mat : ContinuousAt (fun u : Domain r=>h.axes (meridianMark m u)) x:=
      continuousAt_pi.mpr (fun a=>continuousAt_pi.mpr (entries a))
    apply continuousAt_pi.mpr
    intro i
    have eq:=same.mono fun u h=>h i
    have c : ContinuousAt (fun u : Domain r=>BlockStress.conjugate (h.axes (meridianMark m u)) (diagonal (basisVector i))) x:=by
      unfold BlockStress.conjugate
      exact (mat.mul continuousAt_const).mul (continuousAt_pi.mpr fun a=>continuousAt_pi.mpr fun j=>entries j a)
    exact c.congr (eq.mono fun _ h=>h.symm)
  refine ⟨⟨E,cont⟩,read_ _ g (meridianMark_base m base).symm atBase,?_⟩
  intro x
  obtain ⟨h,pt,H,A,B,eq⟩:=reps x
  exact ⟨h,pt,H,A,B,read_ x h pt eq⟩

end
end Ericksen.Plane.ScrewExterior
