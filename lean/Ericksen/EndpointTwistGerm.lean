import Ericksen.PolarPrincipalTransport

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix RadialLift
noncomputable section

/-- The Euclidean pairing with unit angular velocity is the source
radius times the circumferential component in the moving material basis. -/
theorem angular_principal_pairing (A : V → Mat) (p : V) (i : Fin 3) :
    dot (principalColumn A i (F3.source p)) ((axisRotation 1).field (F3.source p))=
      p 0*polarMaterialFrame A p 1 i := by
  simp [dot,principalColumn_apply,axis_rotation_field,F3.source,cyl,polarMaterialFrame,F3.rotation,
    mul_apply,Fin.sum_univ_three,transpose_apply]
  ring

/-- The local material strain, read directly from an isochoric placement,
supplies the ordered polar Gram and the signed volume law near the mark. -/
theorem marked_polar_material_frame {c : Chart} {d : V} {A : V → Mat} {q : V}
    {R Z ψ : P → ℝ} {κ v : ℝ} (hr : 0<q 0) (mark : F3.source q=c.base.coords) (iso : isochoric c)
    (spec : spectralGerm d (placementGram (placed c)) A c.base.coords)
    (reg : ∀ᶠ y in 𝓝 (radiusHeight q),DifferentiableAt ℝ R y ∧ DifferentiableAt ℝ Z y ∧ DifferentiableAt ℝ ψ y)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ v) :
    ∀ᶠ p in 𝓝 q, let Q:=polarMaterialFrame A p
      let L:=unitMeridianGradient R Z ψ κ v (radiusHeight p)
      Q.transpose*Q=1 ∧ L.transpose*L=BlockStress.conjugate Q (diagonal d) ∧ L.det=1 := by
  have ct : Tendsto F3.source (𝓝 q) (𝓝 c.base.coords) := mark ▸ (F3.source_smooth q).continuousAt.tendsto
  have positive : ∀ᶠ p in 𝓝 q,0<p 0 := (continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr)
  filter_upwards [ct.eventually (c.openSource.mem_nhds c.hasBase),ct.eventually spec,
    positive,radiusHeight.continuous.continuousAt.eventually reg,agree.eventuallyEq_nhds,
    polar_volume_of_isochoric_germ iso mark agree] with p hs sp hp sm ag vol
  have frames := material_polar_diagonalization hp
    ((c.smooth.contDiffAt (c.openSource.mem_nhds hs)).differentiableAt (by simp))
    sm.1 sm.2.1 sm.2.2 ag sp.1 sp.2.1
  rw [quotient_volume_reading _ _ sm.1 sm.2.1 sm.2.2] at vol
  exact ⟨frames.1,frames.2,rotation_det_of_area v hp vol⟩

/-- Constancy of either endpoint energy on a nonzero-phase germ forces
the corresponding actual material twist to vanish at the mark.
The quotient fields and material frame are required only locally. -/
theorem endpoint_germ_forces_zero_twist {c : Chart} {d : V} {A : V → Mat} {q : V}
    {R Z ψ : P → ℝ} {κ v : ℝ} (hr : 0<q 0) (mark : F3.source q=c.base.coords) (iso : isochoric c)
    (lo : d 0<d 1) (hi : d 1<d 2) (hk : κ≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (spec : spectralGerm d (placementGram (placed c)) A c.base.coords)
    (reg : ∀ᶠ y in 𝓝 (radiusHeight q),DifferentiableAt ℝ R y ∧ DifferentiableAt ℝ Z y ∧ DifferentiableAt ℝ ψ y)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ v)
    {i : Fin 3} (extreme : i=0 ∨ i=2)
    (endpoint : ∀ᶠ y in 𝓝 (radiusHeight q),let g : P := fun j => partial₂ j ψ y
      g≠0 ∧ quotientForm (inverseRotationMobility R Z v) y g /
        quotientForm (scalarQuotientMobility (fun z => v^2*(R z)^2/(z 0)^2)) y g=d i) :
    principalTwist A i c.base.coords=0 := by
  have frames := marked_polar_material_frame hr mark iso spec reg agree
  have inj : Function.Injective d := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j; fin_cases j <;> first | exact lo | exact hi
  rw [←mark] at spec ⊢
  have sm (j : Fin 3) : DifferentiableAt ℝ (principalColumn A j) (F3.source q) :=
    differentiableAt_pi.mpr fun k => by
      simpa only [principalColumn_apply] using (spec.self_of_nhds.2.2 k j).differentiableAt (by simp)
  have transport := polar_principal_transport inj sm
    (fun y => (unitMeridianGradient R Z ψ κ v y).transpose*unitMeridianGradient R Z ψ κ v y)
    (frames.mono fun _ h => ⟨h.1,h.2.1⟩) i
  apply twist_zero_of_tangent_killing (axisRotation 1) i (spec.mono fun _ h => h.1) sm _ transport
  · rw [←F3.source_map_nhds q hr]
    change ∀ᶠ p in 𝓝 q,dot (principalColumn A i (F3.source p)) ((axisRotation 1).field (F3.source p))=0
    have radii := reg.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds pos)
    filter_upwards [frames,(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr),
      radiusHeight.continuous.continuousAt.eventually radii,radiusHeight.continuous.continuousAt.eventually endpoint]
      with p fr hp rpos law
    obtain ⟨_,_,low,high⟩ := exact_rotation_phase_energy (y:=radiusHeight p) hp rpos hk hv lo hi fr.2.2 fr.1 fr.2.1 law.1
    rw [angular_principal_pairing]
    apply mul_eq_zero_of_right
    apply sq_eq_zero_iff.mp
    rcases extreme with rfl|rfl
    · exact low.mp law.2
    · exact high.mp law.2
  · intro zero
    have z0 := congrFun zero 0
    have z1 := congrFun zero 1
    simp [axis_rotation_field,F3.source,cyl,hr.ne'] at z0 z1
    nlinarith [Real.sin_sq_add_cos_sq (q 1)]

end
end Ericksen.Plane.Meridian
