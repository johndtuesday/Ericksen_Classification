import Ericksen.ProjectorCorotation

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- Local projector representatives with a partition of the identity form
an orthonormal frame in any choices of their signs. -/
theorem director_frame_of_partition (P : Fin 3 → V → Mat) (E : Fin 3 → V → V) (x : V)
    (rep : ∀ i,P i =ᶠ[𝓝 x] Tilt.tensor (E i) (E i))
    (part : ∀ᶠ y in 𝓝 x,∑ i,P i y=1) :
    ∀ᶠ y in 𝓝 x,let B : Mat:=fun i=>E i y; B.transpose*B=1 := by
  have allP:= (eventually_all.mpr rep)
  filter_upwards [allP,part] with y h sum
  ext a b
  have entry:=congrArg (fun M : Mat=>M a b) sum
  simpa only [mul_apply,transpose_apply,Finset.sum_apply,h,Tilt.tensor] using entry

/-- Three global labelled projector fields suffice for the regular-sphere
exclusion. Co-rotation and pressure balance are expressed on the projectors
themselves. The fixed label has zero helicity in every continuous local
unit representative, regardless of its chosen sign. -/
theorem unsigned_sphere_helicity_exclusion (P : Fin 3 → V → Mat) (Y : Generator 1) (center : Y.field 0=0)
    (lines : ∀ i,sphereProjectorGerms (P i))
    (part : ∀ x,dot x x=1 → ∀ᶠ y in 𝓝 x,∑ i,P i y=1)
    (pressure : ∀ i x,dot x x=1 → ∃ p,pressureBalances (P i) p x)
    (motion : ∀ i x,dot x x=1 → ∀ᶠ y in 𝓝 x,projectorCorotatesAt Y (P i) y) :
    ∃ i : Fin 3,∀ x,dot x x=1 → dot (divergence (P i) x) (Y.field x)≤0 ∧
      ∀ e : V → V,ContinuousAt e x → (∀ᶠ y in 𝓝 x,dot (e y) (e y)=1 ∧ P i y=Tilt.tensor e e y) →
        directorHelicity e x=0 := by
  choose E data using fun i=>sphere_analytic_director (P i) (lines i)
  have repr (i) (x : V) (hx : dot x x=1) := (data i x hx).1.2
  have eq (i) (x : V) (hx : dot x x=1) : P i =ᶠ[𝓝 x] Tilt.tensor (E i) (E i):=(repr i x hx).mono fun _ h=>h.2
  have bal (i) (x : V) (hx : dot x x=1) : ∃ p,pressureBalances (Tilt.tensor (E i) (E i)) p x:=
    (pressure i x hx).imp fun _=>representative_pressure_balance (eq i x hx)
  have move (i) (x : V) (hx : dot x x=1) : Tilt.dir Y.field (E i) =ᶠ[𝓝 x] fun y=>Y.rotation (E i y):=by
    have reg : ContDiffAt ℝ 1 (E i) x := (data i x hx).1.1.contDiffAt
    filter_upwards [reg.eventually (by decide),eventually_eventually_nhds.mpr (repr i x hx),motion i x hx] with y hy hr hm
    exact (projector_corotation_iff_director Y (P i) (E i) y (hy.differentiableAt le_rfl)
      (hr.mono fun _ h=>h.1) (hr.mono fun _ h=>h.2)).mp hm
  obtain ⟨i,flat⟩:=regular_sphere_frame_untwisted_label E Y center (fun i x hx=>(data i x hx).1.1)
    (fun x hx=>director_frame_of_partition P E x (fun i=>eq i x hx) (part x hx)) bal move
  refine ⟨i,fun x hx=>⟨?_,fun e ce he=>?_⟩⟩
  · have divEq : divergence (P i) x=divergence (Tilt.tensor (E i) (E i)) x:=by
      ext a;apply Finset.sum_congr rfl;intro b _
      exact DFunLike.congr_fun (((eq i x hx).fun_comp (fun M : Mat=>M a b)).fderiv_eq (𝕜:=ℝ)) _
    rw [divEq];exact (flat x hx).1
  · rcases (data i x hx).2 e ce he with same|flip
    · exact (director_helicity_germ same).symm.trans (flat x hx).2
    · have h:=director_helicity_germ flip
      rw [director_helicity_neg] at h;exact h.symm.trans (flat x hx).2

/-- At every sphere mark the same principal twist vanishes in every
differentiable orthonormal local frame realizing the three labelled
projector germs. The physical frame may vary with the mark. -/
theorem unsigned_sphere_twist_exclusion (P : Fin 3 → V → Mat) (Y : Generator 1) (center : Y.field 0=0)
    (lines : ∀ i,sphereProjectorGerms (P i))
    (part : ∀ x,dot x x=1 → ∀ᶠ y in 𝓝 x,∑ i,P i y=1)
    (pressure : ∀ i x,dot x x=1 → ∃ p,pressureBalances (P i) p x)
    (motion : ∀ i x,dot x x=1 → ∀ᶠ y in 𝓝 x,projectorCorotatesAt Y (P i) y) :
    ∃ i : Fin 3,∀ x,dot x x=1 → ∀ A : V → Mat,
      (∀ᶠ y in 𝓝 x,(A y).transpose*A y=1) → (∀ j,DifferentiableAt ℝ (principalColumn A j) x) →
      (P i =ᶠ[𝓝 x] Tilt.tensor (principalColumn A i) (principalColumn A i)) →
      principalTwist A i x=0 := by
  obtain ⟨i,h⟩:=unsigned_sphere_helicity_exclusion P Y center lines part pressure motion
  refine ⟨i,fun x hx A orth reg rep=>?_⟩
  have unit : ∀ᶠ y in 𝓝 x,dot (principalColumn A i y) (principalColumn A i y)=1:=by
    filter_upwards [orth] with y hy
    simpa [dot,principalColumn_apply,mul_apply] using congrArg (fun M : Mat=>M i i) hy
  rw [principal_twist_helicity orth reg i,(h x hx).2 _ (reg i).continuousAt (unit.and rep),mul_zero,neg_zero]

end
end Ericksen.Plane.Dilation
