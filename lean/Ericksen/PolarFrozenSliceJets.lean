import Ericksen.PolarCartesianPhaseCap
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix

/-- Cartesian projection onto the plane perpendicular to the source spin. -/
def poleDropHeight : V →L[ℝ] P := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.castSucc)

/-- Freeze height while keeping the physical horizontal coordinates unchanged. -/
def poleFreeze (h : ℝ) (y : V) : V := ![0,0,h]+sliceMap (poleDropHeight y)

/-- A Cartesian derivative of the frozen lift of a plane scalar is the
corresponding horizontal derivative, or zero in the axial direction. -/
theorem pole_drop_partial {F : P → ℝ} {x : V} (h : DifferentiableAt ℝ F (poleDropHeight x)) :
    (∀ a : Fin 2, partialD a.castSucc (F ∘ poleDropHeight) x = dir (basisVector a) F (poleDropHeight x)) ∧
    partialD 2 (F ∘ poleDropHeight) x=0 := by
  have eq := (h.hasFDerivAt.comp x poleDropHeight.hasFDerivAt).fderiv
  have hor (a : Fin 2) : poleDropHeight (basisVector a.castSucc)=basisVector a := by
    ext b;fin_cases a <;> fin_cases b <;> rfl
  have ax : poleDropHeight (basisVector 2)=0 := by ext b;fin_cases b <;> rfl
  simp only [partialD,eq,ContinuousLinearMap.comp_apply,hor,ax,map_zero,dir,and_self,implies_true]

/-- The four genuine horizontal second partials of a plane germ lift
unchanged. Every ordered second partial with an axial index vanishes. -/
theorem pole_drop_second {F : P → ℝ} {x : V} (h : ContDiffAt ℝ 2 F (poleDropHeight x)) :
    (∀ a b : Fin 2, partialD a.castSucc (partialD b.castSucc (F ∘ poleDropHeight)) x =
      dir (basisVector a) (dir (basisVector b) F) (poleDropHeight x)) ∧
    (∀ a, partialD a (partialD 2 (F ∘ poleDropHeight)) x=0) ∧
    ∀ b : Fin 2, partialD 2 (partialD b.castSucc (F ∘ poleDropHeight)) x=0 := by
  have reg := poleDropHeight.continuous.continuousAt.tendsto.eventually (h.eventually (by decide))
  have near (b : Fin 2) : partialD b.castSucc (F ∘ poleDropHeight) =ᶠ[𝓝 x] dir (basisVector b) F ∘ poleDropHeight :=
    reg.mono fun _ hy => (pole_drop_partial (hy.differentiableAt (by decide))).1 b
  have zero : partialD 2 (F ∘ poleDropHeight) =ᶠ[𝓝 x] fun _ => 0 :=
    reg.mono fun _ hy => (pole_drop_partial (hy.differentiableAt (by decide))).2
  have db (b : Fin 2) : DifferentiableAt ℝ (dir (basisVector b) F) (poleDropHeight x) :=
    ((h.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact ⟨fun a b => (DFunLike.congr_fun (near b).fderiv_eq _).trans ((pole_drop_partial (db b)).1 a),
    fun a => by simp [partialD,zero.fderiv_eq],fun b => (DFunLike.congr_fun (near b).fderiv_eq _).trans (pole_drop_partial (db b)).2⟩

/-- Freezing height preserves every horizontal coordinate derivative and
eliminates the axial derivative, on a differentiable physical scalar. -/
theorem pole_freeze_partial (h : ℝ) {F : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ F (poleFreeze h x)) :
    ∀ a, partialD a (F ∘ poleFreeze h) x = if a=2 then 0 else partialD a F (poleFreeze h x) := by
  let D := sliceMap.comp poleDropHeight
  have d : HasFDerivAt (poleFreeze h) D x := D.hasFDerivAt.const_add (![0,0,h]:V)
  have basis (a : Fin 3) : D (basisVector a)=if a=2 then 0 else basisVector a := by
    ext b;fin_cases a <;> fin_cases b <;> rfl
  intro a
  rw [partialD,(hf.hasFDerivAt.comp x d).fderiv,ContinuousLinearMap.comp_apply,basis]
  split <;> simp [partialD]

/-- Every ordered horizontal Hessian is unchanged by freezing height,
and any entry containing the axial coordinate is zero. -/
theorem pole_freeze_second (h : ℝ) {F : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 F (poleFreeze h x)) (a b : Fin 3) :
    partialD a (partialD b (F ∘ poleFreeze h)) x =
      if a=2 ∨ b=2 then 0 else partialD a (partialD b F) (poleFreeze h x) := by
  have sm : ContDiff ℝ 2 (poleFreeze h) := contDiff_const.add (sliceMap.comp poleDropHeight).contDiff
  have loc := sm.continuous.continuousAt.tendsto.eventually (hf.eventually (by decide))
  have near := loc.mono fun y hy => pole_freeze_partial h (hy.differentiableAt (by decide)) b
  by_cases hb : b=2
  · have eq : partialD b (F ∘ poleFreeze h) =ᶠ[𝓝 x] fun _ => 0 := by simpa only [if_pos hb] using near
    rw [if_pos (Or.inr hb),partialD,eq.fderiv_eq];simp
  · have eq : partialD b (F ∘ poleFreeze h) =ᶠ[𝓝 x] (partialD b F) ∘ poleFreeze h := by simpa only [if_neg hb] using near
    have db : DifferentiableAt ℝ (partialD b F) (poleFreeze h x) :=
      ((hf.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
    simpa only [hb,or_false] using (DFunLike.congr_fun eq.fderiv_eq (basisVector a)).trans (pole_freeze_partial h db a)

/-- Restriction to the plane through a mark retains the raw two-jet bound. -/
theorem pole_freeze_jet {r A : ℝ} {x : V} {F : V → ℝ} (H : PoleScalarJet r x F A) :
    PoleScalarJet r x (F ∘ poleFreeze (x 2)) A := by
  have fix : poleFreeze (x 2) x=x := by ext a;fin_cases a <;> simp [poleFreeze,poleDropHeight,sliceMap]
  have reg : ContDiffAt ℝ 2 F (poleFreeze (x 2) x) := fix.symm ▸ H.1
  have sm : ContDiff ℝ 2 (poleFreeze (x 2)) := contDiff_const.add (sliceMap.comp poleDropHeight).contDiff
  have fr := reg.comp x sm.contDiffAt
  have pA := (abs_nonneg _).trans H.2.1
  refine ⟨fr,by simpa only [Function.comp_apply,fix] using H.2.1,?_,?_⟩
  · intro a;rw [poleJetD,pole_freeze_partial _ (reg.differentiableAt (by decide)),fix]
    split
    · simpa using pA
    · exact H.2.2.1 a
  · intro a b;rw [pole_scaled_second fr,pole_freeze_second _ reg,fix]
    split
    · simpa using pA
    · rw [←pole_scaled_second H.1];exact H.2.2.2 a b
end
end Ericksen.Plane.Dilation
