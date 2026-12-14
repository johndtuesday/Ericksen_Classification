import Ericksen.WorkDirectionSphere
namespace Ericksen.OneTwist
open Set Filter Topology Metric Matrix MeasureTheory Ericksen.Local Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The sphere-modified work/lift system has a complete solution at the
specified initial state. All three integrals keep their actual initial values. -/
theorem complete_work_sphere {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (C : ℝ) (p : Vec 6 × V) :
    ∃ g : ℝ → Vec 6 × V,g 0=p ∧ ∀ t,HasDerivAt g (workSphereField d γ r C (g t)) t ∧
      workSphereIntegrals d (g t)=workSphereIntegrals d p := by
  obtain ⟨R,sub⟩:=work_sphere_level_bound pos inj p
  exact complete_of_compact_integral_level (work_sphere_field_smooth d γ r C) (work_sphere_integrals_regular d)
    (work_sphere_integrals_invariant pos inj γ r C) p _ (isCompact_closedBall 0 R) sub

/-- A continuous radial coefficient integrates to a positive scale on the
whole real time axis, with initial scale one. -/
theorem work_radial_scale {a : ℝ → ℝ} (reg : Continuous a) :
    ∃ h : ℝ → ℝ,h 0=1 ∧ ∀ t,0<h t ∧ HasDerivAt h (h t*a t) t := by
  let f (t : ℝ):=∫ s in (0:ℝ)..t,a s
  have de (t : ℝ) : HasDerivAt f (a t) t := intervalIntegral.integral_hasDerivAt_right
    (reg.intervalIntegrable ..) (reg.stronglyMeasurableAtFilter _ _) reg.continuousAt
  exact ⟨fun t=>Real.exp (f t),by simp [f],fun t=>⟨Real.exp_pos _,(de t).exp⟩⟩

/-- Both autonomous work systems and their original homogeneous speed
lifts exist for every real time, at every initial pair. Zero initial speed
is included. The construction gives conservation of both work energies. -/
theorem complete_principal_work_lifts {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (u₀ : Vec 6) (v₀ : V) :
    ∃ U : ℝ → Vec 6,∃ B : ℝ → V,U 0=u₀ ∧ B 0=v₀ ∧ ∀ t,
      HasDerivAt U (workOrbitField d r (U t)) t ∧ HasDerivAt B ((workLiftMatrix γ r (U t)).mulVec (B t)) t ∧
      workOrbitEnergy (fun _=>1) (U t)=workOrbitEnergy (fun _=>1) u₀ ∧ workOrbitEnergy d (U t)=workOrbitEnergy d u₀ := by
  let C:=workLiftSquare v₀
  obtain ⟨g,base,spec⟩:=complete_work_sphere pos inj γ r C (u₀,v₀)
  let U:=fun t=>(g t).1
  let v:=fun t=>(g t).2
  have eq (t) := (spec t).1
  have work (t) : HasDerivAt U (workOrbitField d r (U t)) t := (eq t).fst
  have en (t) := (spec t).2
  have initial : U 0=u₀ := congrArg Prod.fst base
  have start : v 0=v₀ := congrArg Prod.snd base
  by_cases zero : v₀=0
  · refine ⟨U,fun _=>0,initial,zero.symm,fun t=>⟨work t,?_,congrFun (en t) 0,congrFun (en t) 1⟩⟩
    simpa using hasDerivAt_const t (0:V)
  have nz : C≠0 := fun h=>zero (dotProduct_self_eq_zero.mp h)
  let a:=fun t=>workRadialRate d γ r C (g t)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t=>(eq t).continuousAt
  obtain ⟨h,one,scale⟩:=work_radial_scale ((work_radial_rate_smooth d γ r C).continuous.comp cg)
  refine ⟨U,fun t=>h t • v t,initial,by change h 0 • v 0=_;rw [one,one_smul,start],fun t=>⟨work t,?_,congrFun (en t) 0,congrFun (en t) 1⟩⟩
  have radius : workLiftSquare (g t).2=C:=congrFun (en t) 2
  have vel : HasDerivAt v ((workLiftMatrix γ r (U t)).mulVec (v t)-a t • v t) t := by
    simpa only [workSphereField,radius,div_self nz,one_smul,v,U,a,workLiftField] using (eq t).snd
  have prod:=(scale t).2.smul vel
  convert prod using 1
  simp [a,Matrix.mulVec_smul,smul_sub,smul_smul,mul_comm]
end
end Ericksen.OneTwist
