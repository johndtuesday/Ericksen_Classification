import Ericksen.FixedLabelPolarRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm KillingFlow

/-- A Cartesian sup-norm estimate gives a Euclidean-length estimate in dimension three. -/
theorem physical_length_le_three_norm (v : V) : readingLength v≤3*‖v‖ := by
  have h:=material_abs_dot_bound v v
  have ll:=readingLength_sq v
  have le:=(le_abs_self (dot v v)).trans h
  change dotProduct v v≤_ at le
  nlinarith [sq_nonneg ‖v‖,norm_nonneg v,Real.sqrt_nonneg (dotProduct v v)]

/-- Removing the logarithmic rotation and dividing by the centered radius exactly
rescales the length of the target spin velocity. -/
theorem corotating_spin_length (D : Generator 1) (p x : V) (away : x≠p) :
    readingLength (D.rotation (x-p))=coneRadius p x*readingLength (D.rotation (corotatingDirection D p x)) := by
  let g:=sphereRotation 0 D.spin
  have eq (w : V) : g.rotation w=D.rotation w:=by
    rw [g.rotation_eq_cross,D.rotation_eq_cross];change crossProduct (KillingData.generator _).spin w=_
    rw [killingData_spin]
  have pr : 0<coneRadius p x:=Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun z=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp z.symm))))
  have iso (t) (w : V) : readingLength (linearPart g t w)=readingLength w:=
    congrArg Real.sqrt (dot_preserved g t w w)
  unfold corotatingDirection
  rw [←eq (linearPart _ _ _),rotation_commutes_spin,iso,eq]
  change _=coneRadius p x*readingLength (D.rotation ((coneRadius p x)⁻¹ • (x-p)))
  rw [map_smul,readingLength_smul (inv_pos.mpr pr).le,←mul_assoc,mul_inv_cancel₀ pr.ne',one_mul]

/-- At a blocked material pole the actual opposite spin velocity vanishes at
a uniform linear rate, including on the full lifted longitude. -/
theorem opposite_polar_spin_speed {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (p : V) (center : c.spatial.field p=0) (U : Mat) {r e : ℝ}
    (ort : U.transpose*U=1) (hr : 0<r) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r)
    (obs : ¬polarCapExtends d c U r e S) :
    ∃ B≥0,∀ z : shellStrip,readingLength (c.spatial.rotation (G z-p))≤B*|z.val.1-e| := by
  obtain ⟨C,pc,tr⟩:=specified_section_pole_traces pos c p center U ort hr S G phys read
  obtain ⟨T,_,trace⟩:=tr e pole
  have axis:=nonremovable_trace_on_axis pos inj c p U T center ort hr pole S G phys read ⟨C,pc,trace⟩ obs
  obtain ⟨A,compact,away,mem⟩:=physical_shell_image_compact pos c.material c.spatial c.sourceCenter p c.source_zero center U ort hr
  obtain ⟨L,bnd⟩:=compact.exists_bound_of_continuousOn (f:=fun x : V=>x-p) (continuous_id.sub continuous_const).continuousOn
  let M:=3*|L|
  have pM : 0≤M:=by dsimp [M];positivity
  refine ⟨M*(3*‖c.spatial.rotation‖*C),by positivity,fun z=>?_⟩
  obtain ⟨f,m,img,_,law,_⟩:=polar_section_representative c U r S G phys read z
  have inside:=img ▸ mem z f m law.self_of_nhds
  have away' : G z≠p:=fun h=>away (h ▸ inside)
  have rb : coneRadius p (G z)≤M:=(physical_length_le_three_norm _).trans
    (mul_le_mul_of_nonneg_left ((bnd _ inside).trans (le_abs_self L)) (by norm_num))
  let v:=corotatingDirection c.spatial p (G z)
  have spin : c.spatial.rotation v=c.spatial.rotation (v-T):=by rw [map_sub,axis,sub_zero]
  have bound:=c.spatial.rotation.le_opNorm (v-T)
  have close : ‖v-T‖≤C*|z.val.1-e|:=by simpa [dist_eq_norm,v] using trace z
  rw [corotating_spin_length _ _ _ away']
  change _*readingLength (c.spatial.rotation v)≤_
  rw [spin]
  calc
    _ ≤ M*(3*(‖c.spatial.rotation‖*(C*|z.val.1-e|))):=mul_le_mul rb ((physical_length_le_three_norm _).trans
        (mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left close (norm_nonneg _))) (by norm_num))) (Real.sqrt_nonneg _) pM
    _ = _:=by ring

/-- On the unit section in an oriented spin-axis ruler the material spin
speed is exactly the absolute angular frequency times the sine of colatitude. -/
theorem material_polar_spin_speed (Y : Generator 1) (q : V) (U : Mat) (ω : ℝ)
    (ort : U.transpose*U=1) (det : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (z : shellStrip) (e : ℝ) (pole : e=0 ∨ e=Real.pi) :
    readingLength (Y.rotation (materialShellMark q U 1 z-q))=|ω| *|Real.sin z.val.1| ∧
    readingLength (Y.rotation (materialShellMark q U 1 z-q))≤|ω| *|z.val.1-e| := by
  let a:=polarDirections z.val.1 z.val.2
  have rot:=shell_rotation_read Y U 1 ω ort det spin (a 0)
  rw [(polar_spin_actions z.val.1 z.val.2).1] at rot
  simp only [one_smul,map_smul,Cartesian.linear_apply,LinearMap.smul_apply] at rot
  have eq : materialShellMark q U 1 z-q=U.mulVec (a 0):=by simp [materialShellMark,shellPoint,a]
  have unit : dotProduct (U.mulVec (a 2)) (U.mulVec (a 2))=1:=by
    simpa [a] using sphere_row_dot (polar_directions_orthogonal U ort z.val.1 z.val.2) 2 2
  have len (b : ℝ) (v : V) : readingLength (b • v)=|b| *readingLength v:=by
    simp only [readingLength,smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_assoc,←pow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [eq,rot,len,len,show readingLength (U.mulVec (a 2))=1 by simp [readingLength,unit],mul_one]
  refine ⟨rfl,mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)⟩
  rcases pole with rfl|rfl
  · simpa using (Real.abs_sin_le_abs (x:=z.val.1))
  · simpa [Real.sin_sub] using (Real.abs_sin_le_abs (x:=z.val.1-Real.pi))

/-- The squared speed is the sum of squared centered radius and squared spin speed. -/
theorem centered_speed_pythagoras (Y : Generator 1) (q x : V) (center : Y.field q=0) :
    properSpeedSq Y x=readingLength (x-q)^2+readingLength (Y.rotation (x-q))^2 := by
  unfold properSpeedSq
  rw [proper_centered_velocity Y q x center,readingLength_sq,readingLength_sq]
  change dotProduct _ _=_
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  have h:=Y.skew (x-q) (x-q);change dotProduct _ _+dotProduct _ _=0 at h;linarith

end
end Ericksen.Plane.Dilation
