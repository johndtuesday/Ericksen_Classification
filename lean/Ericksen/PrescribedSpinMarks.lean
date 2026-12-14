import Ericksen.PureRotationCircles

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- Normalized readings with the actual Cartesian spin vectors prescribed
in both rulers. The origins and radius of the physical representatives may vary. -/
def prescribedSpinMarks (d S T : V) (k l : ℝ) : Set (AugmentedIndex → ℝ) :=
  {x | ∃ w : FixedRotationMark d (dot S S) (dot T T) k l,
    w.material.spin=S ∧ w.spatial.spin=T ∧ fixedMarkState w=x}

/-- Resolving a limit at unit radius keeps both specified spin vectors as
well as their lengths, the full signed state and both force slopes. -/
theorem prescribed_spin_limit_unit {d S T : V} {k l x} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (mem : x∈closure (prescribedSpinMarks d S T k l)) :
    ∃ w : FixedRotationMark d (dot S S) (dot T T) k l,w.material.spin=S ∧ w.spatial.spin=T ∧
      fixedMarkState w=x ∧ w.radius=1 := by
  obtain ⟨z,marks,lim⟩ := mem_closure_iff_seq_limit.mp mem
  choose w hs ht eq using marks
  have cv : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x) := lim.congr fun n => (eq n).symm
  obtain ⟨φ,Y,_,_,mono,st,ctr,rul,_,_⟩ := fixed_mark_subsequence pos inj w cv
  obtain ⟨v,read,one,_,_,sv,tv,_⟩ := physical_limit_unit_mark pos inj (w ∘ φ)
    (cv.comp mono.tendsto_atTop) st ctr rul (s:=S) (t:=T)
    (by simp only [Function.comp_apply,hs]; exact tendsto_const_nhds)
    (by simp only [Function.comp_apply,ht]; exact tendsto_const_nhds)
  exact ⟨v,sv,tv,read,one⟩

/-- The physical set with both vectors fixed is closed in all twenty coordinates. -/
theorem prescribed_spin_closed {d S T : V} {k l : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    IsClosed (prescribedSpinMarks d S T k l) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨v,hs,ht,eq,_⟩ := prescribed_spin_limit_unit pos inj hx
  exact ⟨v,hs,ht,eq⟩

/-- Forgetting the spin directions gives the fixed physical squared-spin locus. -/
theorem prescribed_spin_actual {d S T : V} {k l : ℝ} :
    prescribedSpinMarks d S T k l⊆actualLocus d (dot S S) (dot T T) k l := by
  rintro x ⟨w,_,_,eq⟩; rw [fixed_mark_range]; exact ⟨w,eq⟩

/-- At unit source radius the centered target mark has a meridian radius a
with a² times the target squared spin equal to the measured target speed.
The spectral lower bound controls a uniformly over all such representatives. -/
theorem unit_mark_target_radius {d S T : V} {k l : ℝ} (pos : ∀ i,0<d i)
    (w : FixedRotationMark d (dot S S) (dot T T) k l) (one : w.radius=1)
    (ss : w.material.spin=S) (ts : w.spatial.spin=T) {a b : V}
    (sa : w.material.field a=0) (tb : w.spatial.field b=0) :
    let h := shiftedFrame w.frame a b
    let L := Finset.univ.inf' Finset.univ_nonempty d
    ∃ m : PhysicalMeridian (centeredRotation T) 0 h.point,
      L*dot S S≤dot T T*m.radius^2 := by
  intro h L
  have ltL : 0<L := (Finset.lt_inf'_iff _).mpr fun i _ => pos i
  have bounds (i) : d i∈Icc L (Finset.univ.sup' Finset.univ_nonempty d) :=
    ⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  have lower := (matched_square_bounds pos bounds w.frame w.material w.spatial w.matched).1
  rw [w.measured,one,one_pow,one_mul] at lower
  have rep := centered_pair_frame w.frame w.material w.spatial a b sa tb w.matched
  have same := rep.2.2.2.1
  rw [ts] at same
  let t := centeredRotation T
  have nt : t.spin≠0 := by rw [show t.spin=T from killingData_spin _];exact ts ▸ w.spatial_nonzero
  have axis : t.rotation (t.field 0)=0 := by simp [t,centeredRotation,KillingData.generator_field,KillingData.field]
  have prf := axis_speed_profile t nt axis h.point
  have pitch : pitchSquare t=0 := by simp [pitchSquare,t,centeredRotation,KillingData.generator,dot]
  have target : speedSq t h.point=dot T T*orbitRadiusSq t 0 h.point := by
    rw [prf,pitch,zero_add,show t.spin=T from killingData_spin _]
  have speed : speedSq w.spatial w.frame.point=speedSq t h.point := congrArg (fun v : V => dot v v) same.symm
  rw [speed,target] at lower
  have sPos : 0<dot S S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun e => w.material_nonzero (ss.trans (dotProduct_self_eq_zero.mp e.symm)))
  have off : foot t.spin (h.point-0)≠0 := by
    intro e
    simp only [orbitRadiusSq,e,show dot (0:V) 0=0 from zero_dotProduct _,mul_zero] at lower
    exact (not_le_of_gt (mul_pos ltL sPos)) lower
  obtain ⟨m⟩ := physical_meridian_exists t 0 h.point nt off
  have loc : m.atCoord m.radius 0=h.point := by simpa [PhysicalMeridian.atCoord] using m.based.symm
  exact ⟨m,by rwa [←loc,(m.coordinate_readings m.positive 0).2] at lower⟩

end
end Ericksen.Plane.CylinderModes
