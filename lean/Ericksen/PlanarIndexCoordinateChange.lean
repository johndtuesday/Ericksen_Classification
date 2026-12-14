import Ericksen.PuncturedDiskComposition

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric

/-- A local circle index supplies a punctured neighborhood of nonvanishing.
This uses the coverage of each small circle by its full angular trace. -/
theorem planar_index_punctured_nonzero {F : ℂ → ℂ} {p : ℂ} {k : ℤ} (h : planarLocalIndex F p k) :
    ∃ R : ℝ,0<R ∧ ∀ z∈ball p R,z≠p → F z≠0 := by
  obtain ⟨R,pos,idx⟩:=h
  refine ⟨R,pos,fun z hz ne=>?_⟩
  let r:=dist z p
  have hr : 0<r:=dist_pos.mpr ne
  have atR : z∈range (circleMap p r):=by rw [range_circleMap,abs_of_pos hr];exact Metric.mem_sphere.mpr rfl
  obtain ⟨t,hit⟩:=atR
  exact hit ▸ (idx r hr hz).2.2.1 t

/-- Local indices multiply under composition. Only continuity of the
inner map at its marked point and continuity of the outer map on a
punctured neighborhood are needed beyond the two local winding readings. -/
theorem planar_index_composition {F φ : ℂ → ℂ} {p q : ℂ} {k j : ℤ}
    (atq : φ q=p) (cφ : ContinuousAt φ q) (f : planarLocalIndex F p k)
    (input : planarLocalIndex (fun z=>φ z-p) q j)
    (reg : ∃ R : ℝ,0<R ∧ ContinuousOn F (ball p R \ {p})) :
    planarLocalIndex (F ∘ φ) q (j*k) := by
  obtain ⟨S,hS,cf⟩:=reg
  obtain ⟨T,hT,nz⟩:=planar_index_punctured_nonzero f
  obtain ⟨D,hD,outer⟩:=f
  obtain ⟨E,hE,inner⟩:=input
  let R:=min S (min T D)
  have pos : 0<R:=lt_min hS (lt_min hT hD)
  have rs : R≤S:=min_le_left .. 
  have rt : R≤T:=(min_le_right ..).trans (min_le_left ..)
  have rd : R≤D:=(min_le_right ..).trans (min_le_right ..)
  have localBound : ∀ᶠ z in 𝓝 q,φ z∈ball p R:=cφ.eventually (atq.symm ▸ ball_mem_nhds p pos)
  obtain ⟨V,hV,small⟩:=Metric.mem_nhds_iff.mp localBound
  refine ⟨min E V,lt_min hE hV,fun r hr shr=>?_⟩
  have within (t : ℝ) : circleMap q r t∈ball q V:=by
    change dist _ q<V;rw [dist_eq_norm,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr]
    exact (lt_min_iff.mp shr).2
  have half : R/2<R:=by linarith
  exact punctured_disk_loop_composition F p R k (cf.mono (diff_subset_diff_left (ball_subset_ball rs)))
    (fun z hz=>nz z (ball_subset_ball rt hz)) (R/2) (by positivity) half (outer _ (by positivity) (half.trans_le rd))
    (fun t=>φ (circleMap q r t)) j (inner r hr (lt_min_iff.mp shr).1) (fun t=>by
      simpa only [mem_ball,dist_eq_norm] using small (within t))

/-- Multiplication by a fixed nonzero complex scalar and a perturbation
strictly smaller than the resulting velocity preserve every local winding. -/
theorem planar_index_relative_error {F G : ℂ → ℂ} {p : ℂ} {k : ℤ}
    (h : planarLocalIndex F p k) (b : ℂ) (nb : b≠0)
    (reg : ∀ᶠ z in 𝓝 p,ContinuousAt G z)
    (err : ∀ᶠ z in 𝓝 p,z≠p → ‖G z-b*F z‖<‖b*F z‖) : planarLocalIndex G p k := by
  obtain ⟨R,hR,idx⟩:=h
  obtain ⟨S,hS,near⟩:=Metric.mem_nhds_iff.mp (reg.and err)
  refine ⟨min R S,lt_min hR hS,fun r hr small=>?_⟩
  let γ:=circleMap p r
  have rad (t : ℝ) : dist (γ t) p=r:=by simp [γ,dist_eq_norm,abs_of_pos hr]
  have within (t : ℝ) : γ t∈ball p S:=mem_ball.mpr ((rad _).trans_lt (lt_min_iff.mp small).2)
  have ns (t : ℝ) : γ t≠p:=dist_pos.mp ((rad _).symm ▸ hr)
  have base : hasCircleIndex (fun t=>b*F (γ t)) k:=by
    simpa only [zero_add] using circle_index_product (circle_index_constant b nb) (idx r hr (lt_min_iff.mp small).1)
  apply circle_index_transfer base
  · exact continuous_iff_continuousAt.mpr (fun t=>(near (within t)).1.comp (continuous_circleMap _ _).continuousAt)
  · exact fun t=>congrArg G (periodic_circleMap p r t)
  · intro t
    let u:=G (γ t);let v:=b*F (γ t)
    have non : v≠0:=base.2.2.1 t
    have close : ‖u-v‖<‖v‖:=(near (within t)).2 (ns t)
    have one : ‖u/v-1‖<1:=by
      rw [show u/v-1=(u-v)/v by field_simp,norm_div,div_lt_one (norm_pos_iff.mpr non)]
      exact close
    simpa using Complex.mem_slitPlane_of_norm_lt_one one

/-- A nonzero complex derivative at the marked point gives the displacement
local index plus one. The input map is continuous near the mark and may
be merely real smooth away from it. -/
theorem planar_index_of_complex_derivative {φ : ℂ → ℂ} {q a : ℂ}
    (der : HasDerivAt φ a q) (na : a≠0) (reg : ∀ᶠ z in 𝓝 q,ContinuousAt φ z) :
    planarLocalIndex (fun z=>φ z-φ q) q 1 := by
  have standard : planarLocalIndex (fun z=>z-q) q 1:=
    ⟨1,zero_lt_one,fun r hr _=>by simpa using circle_index_centered_power q r hr 1⟩
  apply planar_index_relative_error standard a na (reg.mono fun _ h=>h.sub continuousAt_const)
  have pos:=norm_pos_iff.mpr na
  filter_upwards [(hasDerivAt_iff_isLittleO.mp der).bound (show 0<‖a‖/2 by positivity)] with z h
  intro ne
  have h' : ‖φ z-φ q-a*(z-q)‖≤‖a‖/2*‖z-q‖:=by simpa [smul_eq_mul,mul_comm a] using h
  change ‖φ z-φ q-a*(z-q)‖<‖a*(z-q)‖
  rw [norm_mul];exact h'.trans_lt (mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

/-- A chart change with nonzero complex derivative at the mark and
a velocity change close to a fixed complex multiplication preserve the
local index. The relative velocity error may vary over the chart. -/
theorem planar_index_conformal_coordinate_change {F G φ : ℂ → ℂ} {p q a b : ℂ} {k : ℤ}
    (atq : φ q=p) (der : HasDerivAt φ a q) (na : a≠0)
    (regφ : ∀ᶠ z in 𝓝 q,ContinuousAt φ z) (f : planarLocalIndex F p k)
    (regF : ∃ R : ℝ,0<R ∧ ContinuousOn F (ball p R \ {p}))
    (nb : b≠0) (regG : ∀ᶠ z in 𝓝 q,ContinuousAt G z)
    (err : ∀ᶠ z in 𝓝 q,z≠q → ‖G z-b*F (φ z)‖<‖b*F (φ z)‖) :
    planarLocalIndex G q k := by
  have input:=planar_index_of_complex_derivative der na regφ
  rw [atq] at input
  have comp:=planar_index_composition atq der.continuousAt f input regF
  rw [one_mul] at comp
  exact planar_index_relative_error comp b nb regG err

end
end Ericksen.Plane.Dilation
