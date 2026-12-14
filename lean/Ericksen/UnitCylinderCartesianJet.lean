import Ericksen.ShiftedScrewTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
open scoped ContDiff

/-- Read one more ordered physical derivative of a smooth germ through
a fixed linear observation on its jet. Only local agreement is needed. -/
theorem local_word_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : V → E) (π : E →L[ℝ] ℝ) (F : V → ℝ) (w : List (Fin 3))
    (eq : π ∘ T =ᶠ[𝓝 (0:V)] rulerWord basisVector F w)
    (sm : ∀ᶠ x in 𝓝 (0:V),DifferentiableAt ℝ T x) (a : Option (Fin 3)) :
    (π.comp (jetSlot a)) ∘ extendJet (fun i _=>basisVector i) T =ᶠ[𝓝 (0:V)] rulerWord basisVector F (slotWord a w) := by
  cases a with
  | none => exact eq
  | some i =>
    filter_upwards [sm,eq.fderiv (𝕜:=ℝ)] with x d near
    change π (fderiv ℝ T x (basisVector i))=fderiv ℝ (rulerWord basisVector F w) x (basisVector i)
    rw [←near,fderiv_comp _ π.differentiableAt d,π.fderiv]; rfl

/-- Every ordered slot of a locally smooth actual third jet agrees with
its scalar Cartesian directional word, including the repeated value slots. -/
theorem measured_cartesian_word_probe (C : V → RulerColumns) (sm : ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ C x)
    (a b c : Option (Fin 3)) (i j : Fin 3) :
    wordProbe a b c i j (measuredThirdJet C 0)=rulerWord basisVector (fun x=>C x i j) (slotWord a (slotWord b (slotWord c []))) 0 := by
  let π := componentMap i j
  let F := fun x=>C x i j
  have one := local_word_projection C π F [] EventuallyEq.rfl (sm.mono fun _ h=>h.differentiableAt (by simp)) c
  have s1 := sm.mono fun _ h=>physical_extend_smooth h
  have s2 := s1.mono fun _ h=>physical_extend_smooth h
  have two := local_word_projection _ (π.comp (jetSlot c)) F _ one (s1.mono fun _ h=>h.differentiableAt (by simp)) b
  exact (local_word_projection _ ((π.comp (jetSlot c)).comp (jetSlot b)) F _ two (s2.mono fun _ h=>h.differentiableAt (by simp)) a).self_of_nhds

/-- The reference cylinder profile is smooth near the positive-radius
mark, for any center tensor. -/
theorem unit_cylinder_gram_smooth (P : Mat) :
    ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ (fun z i j=>unitCylinderGram P z i j) x := by
  let n := fun x : V=>(1+x 0)^2+(x 1)^2
  have pos : ∀ᶠ x in 𝓝 (0:V),0<n x :=
    (show Continuous n by unfold n; fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num [n]))
  filter_upwards [pos] with x px
  have proj (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt (x:=x) (n:=∞)
  have smooth : ContDiffAt ℝ ∞ n x := ((contDiffAt_const.add (proj 0)).pow 2).add ((proj 1).pow 2)
  have sq := smooth.sqrt px.ne'
  have root := (Real.sqrt_pos.mpr px).ne'
  have a : ContDiffAt ℝ ∞ (fun z : V=>(1+z 0)/Real.sqrt (n z)) x :=
    (contDiffAt_const.add (proj _)).div sq root
  have b : ContDiffAt ℝ ∞ (fun z : V=>z 1/Real.sqrt (n z)) x :=
    (proj _).div sq root
  have en (i j : Fin 3) : ContDiffAt ℝ ∞ (fun z=>unitCylinderOrientation z i j) x := by
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact b.neg | exact contDiffAt_const
  apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro j
  simp only [unitCylinderGram,BlockStress.conjugate,mul_apply,transpose_apply]
  exact ContDiffAt.sum fun k _=>(ContDiffAt.sum fun h _=>(en i h).mul (contDiffAt_const (c:=P h k))).mul (en j k)

/-- The collected reference words are the measured Cartesian third jet
of the single cylinder strain profile at zero offset. -/
theorem unit_cylinder_measured_jet (P : Mat) :
    unitScrewThirdJet P=measuredThirdJet (fun z i j=>unitCylinderGram P z i j) 0 := by
  apply sub_eq_zero.mp; apply third_jet_zero_of_probes
  intro a b c i j; rw [map_sub,sub_eq_zero,unit_screw_jet_probe]
  exact (measured_cartesian_word_probe _ (unit_cylinder_gram_smooth P) a b c i j).symm

end
end Ericksen.Plane.CylinderModes
