import Ericksen.RecenteredPoleCenterline

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On the unit section near either pole, physical cylindrical radius controls
angular distance with the same explicit factor at both ends. -/
theorem pole_radius_chord (e θ : ℝ) (pole : e=0 ∨ e=Real.pi) (ang : θ∈Icc 0 Real.pi)
    (near : |θ-e|≤Real.pi/2) : (2/Real.pi)*|θ-e|≤Real.sin θ := by
  have le:=Real.mul_le_sin (abs_nonneg (θ-e)) near
  rcases pole with rfl|rfl
  · simpa [abs_of_nonneg ang.1] using le
  · simpa [abs_of_nonpos (sub_nonpos.mpr ang.2),neg_sub,Real.sin_pi_sub] using le

/-- The nonremovable-cap theorem gives a spectrum-dependent positive floor for
physical radius times bracket size on the unit section. The same constant
works at every lifted longitude and for each reciprocal representative. -/
theorem pole_distance_bracket_floor {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ m>0,∀ (D Y : Generator 1) (U : Mat) (ort : U.transpose*U=1)
      (S : C(shellStrip,realizedSphereInverses d D Y)),(∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) →
      ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S →
      ∀ z : shellStrip,|z.val.1-e|≤Real.pi/2 → ∀ f : BasedFrame d,realizesSphereInverse D Y (S z).val f →
        m<Real.sin z.val.1*‖brackets f.state‖ ∧ ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart →
          m<Real.sin z.val.1*‖brackets g.state‖ := by
  obtain ⟨k,pk,lower⟩:=blocked_angular_brackets pos inj
  have pc : 0<2/Real.pi:=by positivity
  refine ⟨(2/Real.pi)*k,mul_pos pc pk,?_⟩;intro D Y U ort S track e pole bad z near f rep
  have floors:=lower D Y U ort S track e pole bad z f rep
  have le:=pole_radius_chord e z.val.1 pole ⟨z.property.1.1.le,z.property.1.2.le⟩ near
  have transfer (B : ℝ) (pb : 0≤B) (hb : k < |z.val.1-e| * B) : 2/Real.pi*k<Real.sin z.val.1*B:=by
    calc
      _ < (2/Real.pi)*(|z.val.1-e| * B):=mul_lt_mul_of_pos_left hb pc
      _ = (2/Real.pi*|z.val.1-e|)*B:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right le pb
  exact ⟨transfer _ (norm_nonneg _) floors.1,fun g h=>transfer _ (norm_nonneg _) (floors.2 g h)⟩

end
end Ericksen.Plane.Dilation
