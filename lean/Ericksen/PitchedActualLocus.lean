import Ericksen.PitchedMeridianFields

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- Actual positive-radius marks at fixed labelled spectrum, squared angular
rates and both pressure slopes. Both pitches may vary and can specialize to
zero. The radius is measured from a physical axis of the source generator. -/
def screwLocus (d : V) (G H k l : ℝ) : Set (AugmentedIndex ⊕ Fin 2 → ℝ) :=
  {x | ∃ (f : BasedFrame d) (s t : Generator 0) (c : V) (r : ℝ),
    0<r ∧ s.spin≠0 ∧ t.spin≠0 ∧ dot s.spin s.spin=G ∧ dot t.spin t.spin=H ∧
    s.rotation (s.field c)=0 ∧ orbitRadiusSq s c f.chart.base.coords=r^2 ∧ forwardMatch f s t ∧
    forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l ∧
    x=screwStateMark f s t r}

/-- Every actual pitched state has one C² local meridian through it which
stays on the same fixed-data locus and satisfies both enlarged field equations. -/
theorem actual_screw_state_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    ∃ (y : P) (Y : P → AugmentedIndex ⊕ Fin 2 → ℝ),0<y 0 ∧ Y y=x ∧
      ∀ᶠ q in 𝓝 y,Y q∈screwLocus d G H k l ∧ ContDiffAt ℝ 2 Y q ∧
        ∀ i,fderiv ℝ Y q (meridianInputField i q)=screwStateField d G i (Y q) := by
  obtain ⟨f,s,t,c,r,pr,ss,ts,sg,tg,axis,rad,push,fs,bs,mark⟩ := mem
  let y : P := ![r,0]
  have py : 0<y 0 := pr
  obtain ⟨g,X,_,base,near⟩ := local_physical_patch f s t y py pos inj ss push
  let Y := fun q : P=>Sum.elim (X q) (fun i=>screwPitchPair s t i/q 0)
  refine ⟨y,Y,py,?_,?_⟩
  · rw [mark]; exact congrArg (fun z=>Sum.elim z (fun i=>screwPitchPair s t i/r)) base
  filter_upwards [near] with q hq
  obtain ⟨pq,point,value,pm,forward,inverse,sm,fields⟩ := hq
  refine ⟨⟨g q,s,t,c,q 0,pq,ss,ts,sg,tg,axis,?_,pm,forward.trans fs,inverse.trans bs,?_⟩,
    screw_extend_meridian_jets d G (screwPitchPair s t) X pq sm (sg ▸ fields)⟩
  · rw [point]; exact pitched_slice_radius f s y q py.ne' ss axis rad
  · exact congrArg (fun z=>Sum.elim z (fun i=>screwPitchPair s t i/q 0)) value

/-- The based states of every sufficiently exterior physical representative
belong to this locus, measured with their own material radius. -/
theorem exterior_representative_screw_locus {d : V} (f : BasedFrame d) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin≠0) {r : ℝ} {c : V} {m : PhysicalMeridian t c f.point}
    {base : r<m.radius} (A : PhysicalScrewTail f s t m base) {u : Domain r} {h : BasedFrame d}
    (mem : ExteriorWitness f s t m A.sectionMap u h)
    (off : 0<orbitRadiusSq s A.sourceCenter h.chart.base.coords) :
    let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
    screwStateMark h s t δ∈screwLocus d (dot s.spin s.spin) (dot t.spin t.spin)
      (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) := by
  intro δ
  exact ⟨h,s,t,A.sourceCenter,δ,Real.sqrt_pos.mpr off,ss,ts,rfl,rfl,A.center,
    (Real.sq_sqrt off.le).symm,mem.2.1,mem.2.2.1,mem.2.2.2.1,rfl⟩

/-- The original pure-rotation state occurs with the two extra entries zero;
no nearby state is required to retain those zero pitches. -/
theorem pure_state_in_screw_locus {d : V} {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    Sum.elim x (0:P)∈screwLocus d G H k l := by
  obtain ⟨f,s,t,r,pr,ss,ts,sg,tg,ps,pt,push,speed,fs,bs,mark⟩ := mem
  obtain ⟨c,axis,_,profile⟩ := angular_speed_profile s ss
  have eq := profile f.chart.base.coords
  have nz : dot s.spin s.spin≠0 := fun e=>ss (dotProduct_self_eq_zero.mp e)
  have rad : orbitRadiusSq s c f.chart.base.coords=r^2 := by
    apply mul_left_cancel₀ nz
    simp only [pitchSquare,ps,zero_pow (by decide : 2≠0),zero_div,zero_add] at eq
    rw [←eq,speed,sg,mul_comm]
  refine ⟨f,s,t,c,r,pr,ss,ts,sg,tg,axis,rad,push,fs,bs,?_⟩
  rw [mark]; funext i; cases i with
  | inl j => rfl
  | inr j => fin_cases j <;> simp [screwStateMark,screwPitchPair,screwSignedPitch,ps,pt]

end
end Ericksen.Plane.CylinderModes
