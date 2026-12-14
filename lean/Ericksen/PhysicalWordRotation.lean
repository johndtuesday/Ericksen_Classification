import Ericksen.TensorWordRotation
import Ericksen.PhysicalCartesianWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Signed rotation of each fixed based ruler column by the source spin. -/
theorem rotation_in_word_slots {d : V} (f : BasedFrame d) (s : Generator 0) {r : ℝ}
    (hr : r≠0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (a : Fin 3) :
    let D := physicalDirections f s r
    s.rotation (D a)=(-Real.sqrt (dot s.spin s.spin)*slotSign a) • D (rotatedIndex a) := by
  intro D
  obtain ⟨h0,h1,h2⟩ := ruler_rotation_columns f s hr ss pure
  fin_cases a <;> simp [slotSign,rotatedIndex,D,h0,h1,h2]

/-- Fixed-coordinate Gram entries obey the source rotation identity throughout
a neighborhood; the marked ruler is held constant during differentiation. -/
theorem source_gram_turn_germ {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : r≠0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (push : forwardMatch f s t) (i j : Fin 3) :
    let D := physicalDirections f s r
    let ω := Real.sqrt (dot s.spin s.spin)
    lieReading (fun y => sourceGram f D y i j) s.field =ᶠ[𝓝 f.chart.base.coords]
      fun y => ω*(slotSign i*sourceGram f D y (rotatedIndex i) j+slotSign j*sourceGram f D y i (rotatedIndex j)) := by
  intro D ω
  filter_upwards [based_meridian_rebase f,eventually_eventually_nhds.mpr push] with x re matchQ
  obtain ⟨hx,g,chart,_⟩ := re
  have pushq : forwardMatch g s t := by unfold forwardMatch; rw [chart]; exact matchQ
  have eq := matched_gram_rate g s t pushq (D i) (D j)
  unfold placed at eq
  rw [chart] at eq
  let L := fderiv ℝ (placed f.chart) x
  change lieReading (fun y => sourceGram f D y i j) s.field x=
    -(dot (L (s.rotation (D i))) (L (D j))+dot (L (D i)) (L (s.rotation (D j)))) at eq
  rw [eq,rotation_in_word_slots f s hr ss pure i,rotation_in_word_slots f s hr ss pure j,map_smul,map_smul]
  change -(((_ • _) ⬝ᵥ _)+(_ ⬝ᵥ (_ • _)))=_
  rw [smul_dotProduct,dotProduct_smul]
  change -((-ω*slotSign i)*(_ ⬝ᵥ _)+(-ω*slotSign j)*(_ ⬝ᵥ _))=ω*(slotSign i*(_ ⬝ᵥ _)+slotSign j*(_ ⬝ᵥ _))
  ring

/-- Commuting a spin derivative past a constant direction rotates that derivative slot. -/
theorem spin_constant_commutation (s : Generator 0) (v : V) (F : V → ℝ) {x : V} (smooth : ContDiffAt ℝ 2 F x) :
    lieReading (lieReading F (fun _ => v)) s.field x=
      fderiv ℝ (lieReading F s.field) x v-fderiv ℝ F x (s.rotation v) := by
  have ds : HasFDerivAt s.field s.rotation x := by simpa [Generator.field] using (s.rotation.hasFDerivAt (x:=x)).add_const s.translation
  have eq := commutes_on_scalar s.field (fun _ => v) F x smooth ds.differentiableAt (differentiableAt_const _)
  simp only [bracket,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,zero_sub,ds.fderiv,map_neg] at eq
  change lieReading (lieReading F (fun _ => v)) s.field x-fderiv ℝ (lieReading F s.field) x v= -fderiv ℝ F x (s.rotation v) at eq
  linarith

/-- The original material Gram obeys angular equivariance through every
ordered Cartesian derivative, with a rotation term for each slot. -/
theorem source_word_turn_germ {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : r≠0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (push : forwardMatch f s t)
    (w : List (Fin 3)) (i j : Fin 3) :
    let D := physicalDirections f s r
    let F := fun w i j => rulerWord D (fun y => sourceGram f D y i j) w
    let ω := Real.sqrt (dot s.spin s.spin)
    lieReading (F w i j) s.field =ᶠ[𝓝 f.chart.base.coords]
      fun y => ω*turnWord w i j (fun v a b => F v a b y) := by
  intro D F ω
  induction w with
  | nil => exact source_gram_turn_germ f s t hr ss pure push i j
  | cons a w ih =>
    filter_upwards [ih.eventuallyEq_nhds,f.chart.openSource.mem_nhds f.chart.hasBase] with x germ hx
    have reg (v k l) : DifferentiableAt ℝ (F v k l) x := (source_word_smooth f D hx v k l).differentiableAt (by simp)
    have law := spin_constant_commutation s (D a) (F w i j) ((source_word_smooth f D hx w i j).of_le (by decide))
    rw [germ.fderiv_eq,((turn_word_diff w i j reg).hasFDerivAt.const_mul ω).fderiv,rotation_in_word_slots f s hr ss pure a,map_smul,smul_eq_mul] at law
    change lieReading (F (a::w) i j) s.field x=ω*fderiv ℝ (fun y => turnWord w i j (fun v k l => F v k l y)) x (D a)-
      (-ω*slotSign a)*F (rotatedIndex a::w) i j x at law
    rw [turn_word_derivative w i j reg] at law
    change _=ω*(slotSign a*F (rotatedIndex a::w) i j x+turnWord w i j (fun v k l => fderiv ℝ (F v k l) x (D a)))
    rw [law]; ring

/-- A based angular Cartesian derivative is a linear combination of words
one order lower, valid for every physical state and every finite order. -/
theorem actual_word_angular {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (w : List (Fin 3)) (i j : Fin 3) :
    markedWord d G (1::w) i j x=turnWord w i j (fun v a b => markedWord d G v a b x) := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let G := dot s.spin s.spin
  let D := physicalDirections f s r
  let o := f.chart.base.coords
  let F := fun w i j => rulerWord D (fun y => sourceGram f D y i j) w
  let ω := Real.sqrt G
  let x := normMark f t r
  have read (v a b) : markedWord d G v a b x=r^v.length*F v a b o := marked_word_original f s t hr ss pure pos inj push rad v a b
  have terms := turn_word_congr w i j (F:=fun v a b => markedWord d G v a b x) (H:=fun v a b => r^w.length*F v a b o)
    (fun v grade a b => by dsimp only; rw [read,grade])
  change markedWord d G (1::w) i j x=turnWord w i j (fun v a b => markedWord d G v a b x)
  rw [terms,turn_word_scale,read]
  have law := (source_word_turn_germ f s t hr.ne' ss pure push w i j).self_of_nhds
  have arm : (ω*r) • D 1=s.field o := spin_times_angular f s hr.ne' ss
  change fderiv ℝ (F w i j) o (s.field o)=ω*turnWord w i j (fun v a b => F v a b o) at law
  rw [←arm,map_smul,smul_eq_mul] at law
  have nz : ω≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm)))).ne'
  have h : r*fderiv ℝ (F w i j) o (D 1)=turnWord w i j (fun v a b => F v a b o) := by
    apply mul_left_cancel₀ nz; rw [←mul_assoc]; exact law
  change r^(w.length+1)*fderiv ℝ (F w i j) o (D 1)=_
  rw [pow_succ,mul_assoc,h]

end
end Ericksen.Plane.CylinderModes
