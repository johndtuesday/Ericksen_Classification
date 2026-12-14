import Ericksen.AngularEndLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- A pole in the spin-adapted orthogonal ruler is fixed by the actual spatial rotation. -/
theorem aligned_sphere_pole_axial (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) {e : ℝ} (pole : e=0 ∨ e=Real.pi) :
    Y.rotation (angularSphereMap U ort (e,0)).val=0 := by
  have eq:=shell_rotation_read Y U 1 ω ort det spin (polarDirections e 0 0)
  rw [(polar_spin_actions e 0).1] at eq
  rcases pole with rfl|rfl <;> simpa [angularSphereMap,regularShellMark,shellPoint,Cartesian.linear_apply] using eq

/-- For a paired axial trace, the two actual derivatives on the fixed terminal radial
vectors converge at a linear angular rate on the whole strip, uniformly over representatives. -/
theorem angular_radial_columns {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1)
    (q X : V) (cq : D.field q=0) (cy : Y.field 0=0) (ma : D.rotation (X-q)=0)
    (U : Mat) (ort : U.transpose*U=1) {e : ℝ} (pole : e=0 ∨ e=Real.pi)
    (sp : Y.rotation (angularSphereMap U ort (e,0)).val=0) (S : C(shellStrip,realizedSphereInverses d D Y))
    (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {C : ℝ} (pc : 0≤C) (lim : ∀ z : shellStrip,dist (materialReading (S z)) X≤C*|z.val.1-e|) :
    ∃ L>0,∀ (z : shellStrip) (f : BasedFrame d),realizesSphereInverse D Y (S z).val f →
      let n:=(angularSphereMap U ort (e,0)).val
      ‖fderiv ℝ (placed f.chart) f.chart.base.coords (X-q)-n‖≤L*|z.val.1-e| ∧
      ‖fderiv ℝ (inverseCoord f.chart) f.point n-(X-q)‖≤L*|z.val.1-e| := by
  obtain ⟨M,pM,bound⟩:=terminal_paired_radial_errors pos inj D Y
  refine ⟨M*(C+1),by positivity,?_⟩
  intro z f rep n
  have rad:=bound q 0 X n cq cy ma (by simpa using sp) f rep.2.2
  simp only [sub_zero] at rad
  have dm:=lim z;rw [material_reading_eq f rep] at dm
  have ds : dist f.point n≤|z.val.1-e|:=by
    rw [rep.1,show (S z).val.base=angularSphereMap U ort z.val from track z]
    simpa using shell_pole_distance 0 U ort zero_lt_one pole z.val.1 z.val.2
  have budget:=mul_le_mul_of_nonneg_left (add_le_add dm ds) pM.le
  have cost : M*(dist f.chart.base.coords X+dist f.point n)≤M*(C+1)*|z.val.1-e|:=by linarith
  exact ⟨rad.1.trans cost,rad.2.trans cost⟩

/-- One fully twisting off-axis germ gives a single nonremovable pole, its actual
Cartesian axial material endpoint and a fixed reciprocal spectral label on all longitudes.
The norm-ratio flatness, differential bounds and Cartesian limit refer to that same development. -/
theorem marked_angular_spectral_pole {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)),
      U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧
      (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      ∃ (e : ℝ) (X : V) (i : Fin 3) (N : ℕ),(e=0 ∨ e=Real.pi) ∧ 1≤N ∧
        ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ D.rotation (X-q)=0 ∧
        Y.rotation (angularSphereMap U ort (e,0)).val=0 ∧ (∀ j : Fin 3,dot (X-q) (X-q)=(d j)⁻¹ ↔ j=i) ∧
        ∃ C≥0,(∀ z : shellStrip,dist (materialReading (S z)) X≤C*|z.val.1-e|) ∧
        ∃ h : BasedFrame (fun j=>(d j)⁻¹),h.chart=reciprocalChart f.chart ∧ ∃ K>0,∃ η>0,
          let c:=poleSeedBand h Y D 0 cy
          let G (z : shellStrip):=materialReading (S z)
          polarSpectralRates (fun j=>(d j)⁻¹) c U 1 e (ambientInverseStrip S) G N i K η ∧
          polarDifferentialRate (fun j=>(d j)⁻¹) c q U e (ambientInverseStrip S) ((N:ℝ)⁻¹) K η ∧
          ∀ z : shellStrip,|z.val.1-e|≤η → |placedRadiusSq id q (G z)-(d i)⁻¹|≤K*|z.val.1-e|^(1+(N:ℝ)⁻¹) := by
  obtain ⟨N,pn,flat⟩:=blocked_inverse_flatness pos inj (based_pressure_volume f)
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,obs⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨h,ch,i,K,pk,η,pη,rates,diff,est⟩:=flat D Y q cq cy U ort det ω spin S track b f rep e pole obs
  obtain ⟨C,pc,both⟩:=inverse_strip_material_limits pos inj D Y cy U ort S track b f rep
  obtain ⟨X,distLe⟩:=both e pole
  have lim:=angular_end_tendsto distLe
  have axis:=blocked_material_axis pos inj D Y q cq U ort S track b pole obs X lim
  have radius:=angular_end_radius pole pη (by positivity : 0<1+(N:ℝ)⁻¹) q X lim est
  exact ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,X,i,N,pole,pn,obs,axis,aligned_sphere_pole_axial Y U ort det ω spin pole,
    fun j=>⟨fun hj=>inj (inv_injective (hj.symm.trans radius)),fun eq=>eq ▸ radius⟩,C,pc,distLe,h,ch,K,pk,η,pη,rates,diff,est⟩
end
end Ericksen.Plane.Dilation
