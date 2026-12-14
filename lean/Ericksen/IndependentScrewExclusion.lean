import Ericksen.PitchedKillingAlgebra

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- Any member with nonzero material translation and zero spin forces a vanishing spatial twist at the original mark. -/
theorem matched_translation_data_loses_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {v : KillingData × KillingData} (mem : v∈matchedKillingSpace f.chart)
    (spin : v.1.1=0) (trans : v.1.2≠0) : ∃ i,principalTwist f.axes i f.point=0 := by
  apply zero_spin_match_loses_twist f pos inj v.1.generator v.2.generator ((killingData_spin _).trans spin) trans
  simpa only [forwardMatch,KillingData.generator_field] using mem

/-- A genuinely pitched material screw and any independent matched Killing pair exclude full twisting, without a dimension bound or a pressure assumption. -/
theorem independent_pitched_killings_lose_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace f.chart) (hq : q∈matchedKillingSpace f.chart)
    (pitch : dotProduct p.1.1 p.1.2≠0) (indep : ∀ a : ℝ,q.1≠a • p.1) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  obtain ⟨v,hv,zero,nz⟩ := matched_translation_from_pitched_pair hp hq pitch indep
  exact matched_translation_data_loses_twist f pos inj hv zero nz

/-- Under the fixed-spectrum dimension bound, two independent common Killing fields always exclude full twisting, including two genuinely pitched screws. -/
theorem independent_killings_lose_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace f.chart) (hq : q∈matchedKillingSpace f.chart)
    (nz : p.1≠0) (indep : ∀ a : ℝ,q.1≠a • p.1) : ∃ i,principalTwist f.axes i f.point=0 := by
  by_contra! twist
  let s := p.1.generator
  let t := p.2.generator
  have rot : forwardMatch f s t := by simpa only [s,t,forwardMatch,KillingData.generator_field] using hp
  have nontriv : s.spin≠0 ∨ s.translation≠0 := by
    by_contra! z
    exact nz (Prod.ext ((killingData_spin _).symm.trans z.1) z.2)
  obtain ⟨_,_,pitch,_,_⟩ := fully_twisting_requires_two_pitches f pos inj bound s t nontriv rot twist
  have nc : dotProduct p.1.1 p.1.2≠0 := by
    intro h
    have zero : dot s.spin s.translation=0 := (congrArg (fun a=>dot a s.translation) (killingData_spin p.1)).trans h
    simp [pitchSquare,zero] at pitch
  obtain ⟨i,hi⟩ := independent_pitched_killings_lose_twist f pos inj hp hq nc indep
  exact twist i hi

/-- A proper similarity together with a nontrivial matched Killing field excludes full twisting already on the base chart. Neither a radial mode premise nor an off-axis premise is needed. -/
theorem proper_and_killing_lose_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) {a : ℝ} (D E : Generator a) (rate : a≠0) (s t : Generator 0)
    (nz : s.spin≠0 ∨ s.translation≠0) (sim : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x)) (rot : forwardMatch f s t) :
    ∃ i,principalTwist f.axes i f.point=0 := by
  by_contra! twist
  obtain ⟨ss,_,pitch,_,_⟩ := fully_twisting_requires_two_pitches f pos inj bound s t nz rot twist
  have nonzero : dot s.spin s.translation≠0 := by intro z; simp [pitchSquare,z] at pitch
  have off : s.field f.chart.base.coords≠0 := by
    intro e
    apply nonzero
    have h := congrArg (fun y=>dotProduct s.spin y) e
    simpa [Generator.field,s.rotation_eq_cross,dotProduct_add,dot_self_cross,dot] using h
  have rank := proper_similarity_forces_second_killing f pos inj D E s t rate ss off sim rot
  obtain ⟨q,hq,ind⟩ := second_matched_velocity f pos inj s t ss rot rank
  let p := (s.data,t.data)
  have hp : p∈matchedKillingSpace f.chart := by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_
    simpa only [p,Generator.data_field] using rot
  have indep (c : ℝ) : q.1≠c • p.1 := by
    intro eq
    apply ind c
    have atq : fderiv ℝ (placed f.chart) f.chart.base.coords (q.1.field f.chart.base.coords)=q.2.field f.point := hq.self_of_nhds
    rw [←atq,eq]
    have vec (x : V) : (c • p.1).field x=c • s.field x := by
      rw [←s.data_field]; simp [p,KillingData.field,LinearMap.smul_apply,smul_add]
    rw [vec,map_smul,rot.self_of_nhds]; rfl
  obtain ⟨i,hi⟩ := independent_pitched_killings_lose_twist f pos inj hp hq nonzero indep
  exact twist i hi
end
end Ericksen.Plane.CylinderModes
