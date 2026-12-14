import Ericksen.LocalMeridianRigidity
import Ericksen.CylinderAxialMatch

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- At a single normalized positive-radius physical mark, the local
placement has the listed F5 form with logarithmic shear fixed by the
Euler drift. The two meridian scales are conclusions. -/
theorem local_physical_log_cylinder {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (hk : 0<k) (m : RealizedMeridianMark d G k p) :
    ∃ a b : ℝ,∃ ha : 0<a,∃ vol : a^2*k*b=1,
      listedFamily m.frame.chart (.logCylinder a k (k*m.drift) b 1 ha one_pos vol) := by
  obtain ⟨α,ha,h⟩ := local_physical_meridian_scales hp hk m
  obtain ⟨vol,listed⟩ := calibrated_mark_listed m hp (Real.sqrt_pos.mpr ha) (b:=1/(k*α))
    (by simpa [div_eq_mul_inv,mul_comm] using h)
  exact ⟨_,_,_,vol,listed⟩

/-- An original off-axis simple-spectrum rank-one physical similarity
patch is impossible from its local data alone. -/
theorem no_local_physical_rank_one_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {p : P} {k : ℝ} (b : PhysicalSimilarityPatch d G k p) : False := by
  obtain ⟨hk,⟨m⟩⟩ := physical_similarity_patch_realizes pos inj b
  obtain ⟨α,ha,h⟩ := local_physical_meridian_scales (rank_one_source_radius b) hk m
  exact no_calibrated_rank_one_patch pos inj b (Real.sqrt_pos.mpr ha) (b:=1/(k*α))
    (by simpa [div_eq_mul_inv,mul_comm] using h)

/-- An off-axis matched Killing generator with nonzero material spin
and a matched similarity of common nonzero rate force at least two
Killing directions on the original chart of a positive simple frame. -/
theorem proper_similarity_forces_second_killing {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {a : ℝ} (D E : Generator a) (s t : Generator 0) (rate : a≠0) (spin : s.spin≠0)
    (off : s.field f.chart.base.coords≠0)
    (sim : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x))
    (rot : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    2≤Module.finrank ℝ (matchedKillingSpace f.chart) := by
  let R : matchedKillingSpace f.chart := ⟨(s.data,t.data),by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_
    simpa only [Generator.data_field] using rot⟩
  have nz : R≠0 := fun h => spin (congrArg (fun v : matchedKillingSpace f.chart => v.val.1.1) h)
  have positive : 0<Module.finrank ℝ (matchedKillingSpace f.chart) := by
    letI : Nontrivial (matchedKillingSpace f.chart) := ⟨R,0,nz⟩
    exact Module.finrank_pos
  by_contra! fail
  have dim : Module.finrank ℝ (matchedKillingSpace f.chart)=1 := by omega
  obtain ⟨G,agreement,_⟩ := local_centered_quotient_unique f pos inj D E s t rate spin off dim sim rot
  exact no_local_physical_rank_one_patch pos inj
    {frame:=f,rate:=a,proper_rate:=rate,sourceSimilarity:=D,targetSimilarity:=E,
     sourceRotation:=s,targetRotation:=t,spin:=spin,off:=off,dimension:=dim,sim:=sim,rot:=rot,
     ratio:=rfl,mark:=rfl,quotient:=agreement}

/-- A second actual matched Killing direction on a simple-spectrum
chart yields a paired target velocity independent of the specified
rotation at the very same mark. -/
theorem second_matched_velocity {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0)
    (rot : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (rank : 2≤Module.finrank ℝ (matchedKillingSpace f.chart)) :
    ∃ p : KillingData × KillingData,p∈matchedKillingSpace f.chart ∧ ∀ a : ℝ,p.2.field f.point≠a • t.field f.point := by
  let R : matchedKillingSpace f.chart := ⟨(s.data,t.data),by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_
    simpa only [Generator.data_field] using rot⟩
  have nz : R≠0 := fun h => ns (congrArg (fun v : matchedKillingSpace f.chart => v.val.1.1) h)
  by_contra! all
  have dim := (finrank_eq_one_iff_of_nonzero' R nz).mpr (fun p => by
    obtain ⟨a,h⟩ := all p.val p.property
    refine ⟨a,Subtype.ext (matched_eq_of_value f pos inj (a • R).property p.property ?_)⟩
    change materialKillingValue f.chart.base.coords (a • R.val)=p.val.1.field f.chart.base.coords
    rw [map_smul]; change a • s.data.field f.chart.base.coords=_
    rw [Generator.data_field]
    apply placed_derivative_injective f.chart f.chart.hasBase
    have law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (p.val.1.field x)=p.val.2.field (placed f.chart x) := p.property
    rw [map_smul,rot.self_of_nhds,law.self_of_nhds]; exact h.symm)
  omega

/-- For a pure pair with nonzero spins, off the material axis and with
a nonzero forward or inverse pressure slope, Killing dimension at least
two gives a marked F5 germ in the original two Cartesian poses. -/
theorem cylinder_of_matched_killing_rank {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (rank : 2≤Module.finrank ℝ (matchedKillingSpace f.chart)) : Nonempty (MarkedCylinder f.chart) := by
  obtain ⟨p,mem,indep⟩ := second_matched_velocity f pos inj s t ns push rank
  obtain ⟨source,target⟩ := pure_rotation_central f pos inj s t ns ps push slope p mem
  obtain ⟨c,e,mat⟩ := commuting_axis_decomposition s.data p.1 ns source
  obtain ⟨h,k,sp⟩ := commuting_axis_decomposition t.data p.2 nt target
  simp only [Generator.data_field] at mat sp
  have kn : k≠0 := by intro z; exact indep h (by simpa [z] using sp f.point)
  have eq : ∀ᶠ x in 𝓝 f.chart.base.coords,c • t.field (placed f.chart x)+e • fderiv ℝ (placed f.chart) x s.spin=
        h • t.field (placed f.chart x)+k • t.spin := by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_ at mem
    filter_upwards [push,mem] with x fst snd
    rw [mat,map_add,map_smul,map_smul,fst,sp] at snd; exact snd
  have en : e≠0 := by
    intro z; apply indep c
    have ce := (show ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (p.1.field x)=p.2.field (placed f.chart x) from mem).self_of_nhds
    rw [mat,z,zero_smul,add_zero,map_smul,push.self_of_nhds] at ce; exact ce.symm
  let a := e⁻¹*(h-c)
  let b := e⁻¹*k
  have axial : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x s.spin=a • t.field (placed f.chart x)+b • t.spin := by
    filter_upwards [eq] with x hx
    have scaled : e • fderiv ℝ (placed f.chart) x s.spin=(h-c) • t.field (placed f.chart x)+k • t.spin := by
      rw [sub_smul]; abel_nf at hx ⊢; linear_combination (norm := abel) hx
    rw [show a=e⁻¹*(h-c) from rfl,show b=e⁻¹*k from rfl,←smul_smul,←smul_smul,←smul_add,←scaled,smul_smul,inv_mul_cancel₀ en,one_smul]
  have speed := axial_speed_germ _ f.inc.1 s t a b push axial
  exact (cylinder_of_axial_speed f.chart f.inc (based_material_readings f) s t ns ps pt off a b _ (mul_ne_zero (inv_ne_zero en) kn) push axial speed).2.2.2

end
end Ericksen.Plane
