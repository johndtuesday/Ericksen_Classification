import Ericksen.OrientedLeafCoordinates
import Ericksen.PolarReciprocalLabel
import Ericksen.DirectorPressureTransport
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A smooth director whose projector has a differentiable balancing
pressure has a pressure smooth throughout a neighborhood of the mark. -/
theorem leaf_director_pressure_smooth {e : V → V} {p : V → ℝ} {x : V}
    (sm : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ e y) (bal : pressureBalances (Tilt.tensor e e) p x) :
    ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ p y := by
  have dp:=(pressure_iff_primitive _ _ _).mp bal
  obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp (sm.and dp)
  have sr (y) (hy : y∈U) : ContDiffAt ℝ ∞ (forceForm (Tilt.tensor e e)) y := by
    apply ContDiffAt.sum;intro i _
    apply ContDiffAt.smul _ contDiffAt_const
    apply ContDiffAt.sum;intro j _
    have ent:= (contDiffAt_pi.mp (sub hy).1 i).mul (contDiffAt_pi.mp (sub hy).1 j)
    exact (ent.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have sp : ContDiffOn ℝ ∞ p U := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen op).mpr
    exact ⟨fun _ h=>(sub h).2.differentiableAt.differentiableWithinAt,
      (show ContDiffOn ℝ ∞ (forceForm (Tilt.tensor e e)) U from fun y h=>(sr y h).contDiffWithinAt).congr
        (fun _ h=>(sub h).2.fderiv)⟩
  filter_upwards [op.mem_nhds mem] with y h using sp.contDiffAt (op.mem_nhds h)

/-- The three smooth, zero-sum pressures belong to the actual signed
spatial director projectors of an incompressible fixed-spectrum frame. -/
theorem physical_leaf_pressures {d : V} (f : BasedFrame d) (inj : Function.Injective d) :
    ∃ p : Fin 3 → V → ℝ,(∀ y,p 0 y+p 1 y+p 2 y=0) ∧
      (∀ i,pressureBalances (Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i)) (p i) f.point) ∧
      ∀ᶠ y in 𝓝 f.point,∀ i,ContDiffAt ℝ ∞ (p i) y := by
  obtain ⟨p,sum,near⟩:=Spectrum.frame_pressures f.chart f.inc d inj f.axes (f.frame.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
  obtain ⟨U,op,mem,_,val⟩:=near
  have tensor (i : Fin 3) : (fun z=>BlockStress.conjugate (f.axes z) (diagonal (basisVector i)))=
      Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i) := by
    funext z a b
    simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,Tilt.tensor,principalColumn_apply]
  have bal (i : Fin 3) : pressureBalances (Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i)) (p i) f.point := by
    filter_upwards [op.mem_nhds mem] with y hy
    simpa only [tensor] using val y hy i
  refine ⟨p,fun y=>by simpa only [Fin.sum_univ_three] using sum y,bal,eventually_all.mpr fun i=>?_⟩
  apply leaf_director_pressure_smooth _ (bal i)
  exact f.frame.mono fun y hy=>contDiffAt_pi.mpr fun j=>by simpa only [principalColumn_apply] using hy.2.2.2 j i

/-- The pressure-scaled covector is dual to the actual exponentially
rescaled director in the spatial Cartesian ruler. -/
def pressureLeafForm (e : V → V) (p : V → ℝ) : LeafForm := fun y=>axisForm (Real.exp (p y) • e y)

/-- Smoothness of the scaled covector under local pressure and frame regularity. -/
theorem pressure_leaf_form_smooth {e : V → V} {p : V → ℝ} {x : V}
    (se : ContDiffAt ℝ ∞ e x) (sp : ContDiffAt ℝ ∞ p x) : ContDiffAt ℝ ∞ (pressureLeafForm e p) x := by
  change ContDiffAt ℝ ∞ (fun y=>∑ i : Fin 3,(Real.exp (p y) • e y) i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x
  apply ContDiffAt.sum;intro i _
  exact (contDiffAt_pi.mp (sp.exp.smul se) i).smul contDiffAt_const

/-- Its exterior derivative measures precisely the oriented area times
the director helicity and the positive exponential pressure factor. -/
theorem pressure_leaf_exterior {e : V → V} {p : V → ℝ} {x : V} (de : DifferentiableAt ℝ e x)
    (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1) (bal : pressureBalances (Tilt.tensor e e) p x) (A B : V) :
    leafExterior (pressureLeafForm e p) x A B=Real.exp (p x)*directorHelicity e x*dot (crossProduct A B) (e x) := by
  let v:=fun y=>Real.exp (p y) • e y
  have dv : DifferentiableAt ℝ v x := bal.self_of_nhds.1.exp.smul de
  have da : DifferentiableAt ℝ (pressureLeafForm e p) x := by
    change DifferentiableAt ℝ (fun y=>∑ i : Fin 3,v y i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x
    exact DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp dv i).smul (differentiableAt_const _)
  have rate (u w : V) : fderiv ℝ (pressureLeafForm e p) x u w=dot (fderiv ℝ v x u) w := by
    have eval:=((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x da.hasFDerivAt).fderiv
    have form : (fun y=>pressureLeafForm e p y w)=(fun y=>dot (v y) w) := funext fun _=>axisForm_apply _ _
    have dotRate:=Tilt.dot_derivative (fun _=>u) v (fun _=>w) dv (differentiableAt_const _)
    change fderiv ℝ (fun y=>dot (v y) w) x u=_ at dotRate
    rw [←form] at dotRate
    change fderiv ℝ (fun y=>pressureLeafForm e p y w) x=_ at eval
    rw [eval] at dotRate
    simpa [Tilt.dir,dot] using dotRate
  rw [leafExterior,rate,rate,director_curl_area dv,director_pressure_curl de unit bal]
  exact dotProduct_smul .. |>.trans (by rfl)
end
end Ericksen.OneTwist
