import Ericksen.InvariantLevelPrimitives
import Ericksen.DirectorReadingInverse

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.OneTwist Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A smooth invariant and smooth director give smooth gradient and cross-product fields. -/
theorem director_fields_smooth {u : V → ℝ} {m : V → V} {y : V}
    (su : ContDiffAt ℝ ∞ u y) (sm : ContDiffAt ℝ ∞ m y) :
    ContDiffAt ℝ ∞ (invariantGradient u) y ∧
    ContDiffAt ℝ ∞ (fun x => crossProduct (invariantGradient u x) (m x)) y := by
  have sg : ContDiffAt ℝ ∞ (invariantGradient u) y := contDiffAt_pi.mpr fun i =>
    (su.fderiv_right (by simp)).clm_apply (contDiffAt_const (c:=basisVector i))
  have g := contDiffAt_pi.mp sg
  have d := contDiffAt_pi.mp sm
  refine ⟨sg,contDiffAt_pi.mpr ?_⟩
  intro i; fin_cases i <;> simp only [cross_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact ((g 1).mul (d 2)).sub ((g 2).mul (d 1))
  exact ((g 2).mul (d 0)).sub ((g 0).mul (d 2))
  exact ((g 0).mul (d 1)).sub ((g 1).mul (d 0))

/-- Lemma B.7 on a smooth regular physical patch. Integrate the two dual
tangent readings, invert them with the invariant itself, and recover the
two prescribed velocity columns and exact oriented volume near the mark. -/
theorem physical_director_coordinates {u : V → ℝ} {m : V → V} {z : V} {q : ℝ → ℝ}
    (su : ContDiffAt ℝ ∞ u z) (sm : ContDiffAt ℝ ∞ m z)
    (regular : invariantGradient u z≠0)
    (law : ∀ᶠ y in 𝓝 z,dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧
      (jac m y).trace=0 ∧ fderiv ℝ m y (m y)=q (u y) • invariantGradient u y) :
    let b : V:=![0,0,u z]
    ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧
      ∀ᶠ t in 𝓝 b,u (X t)=t 2 ∧ pd 0 X t=m (X t) ∧
      pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t)) ∧ (jac X t).det=1 := by
  let g:=invariantGradient u
  let w:=fun y => crossProduct (g y) (m y)
  let s:=fun y => dot (g y) (g y)
  let a : LeafForm := fun y => lower (m y)
  let d : LeafForm := fun y => (s y)⁻¹ • lower (w y)
  have fields := director_fields_smooth su sm
  have near : ∀ᶠ y in 𝓝 z,g y≠0 := fields.1.continuousAt.eventually_ne regular
  have nz {y} (h : g y≠0) : s y≠0 := fun e => h (dotProduct_self_eq_zero.mp e)
  have reg : ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ d z := by
    have ss : ContDiffAt ℝ ∞ s z := by
      have eq : s = fun t => lower (g t) (g t) := funext fun t => by simp [s,lower_apply,axisForm_apply]
      rw [eq]
      exact (lower.contDiff.contDiffAt.comp z fields.1).clm_apply fields.1
    exact ⟨lower.contDiff.contDiffAt.comp _ sm,(ss.inv (nz regular)).smul (lower.contDiff.contDiffAt.comp _ fields.2)⟩
  have swap (h k : V) : dot h k=dot k h := by simp only [dot,mul_comm]
  have vals : ∀ᶠ y in 𝓝 z,a y (m y)=1 ∧ a y (w y)=0 ∧ d y (m y)=0 ∧ d y (w y)=1 ∧
      fderiv ℝ u y (m y)=0 ∧ fderiv ℝ u y (w y)=0 := by
    filter_upwards [law,near] with y h n
    obtain ⟨mw,gw,ww,_⟩:=director_frame_metric h.1 h.2.1
    change dot (m y) (w y)=0 at mw
    change dot (g y) (w y)=0 at gw
    change dot (w y) (w y)=s y at ww
    have mg : dot (m y) (g y)=0 := h.2.1
    simp [a,d,lower_apply,axisForm_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ww,mw,swap (w y) (m y),nz n, invariant_differential,← show g=invariantGradient u from rfl,
      gw,h.1,swap (g y) (m y),mg]
  obtain ⟨c,cz,sc,si,first⟩:=preliminary_director_reading su
    regular law.self_of_nhds.1 law.self_of_nhds.2.1
  have finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} (s : ContDiffAt ℝ ∞ f z) :=
    (s.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have both : ∀ᶠ y in 𝓝 z,leafExterior a y (m y) (w y)=0 ∧ leafExterior d y (m y) (w y)=0 := by
    filter_upwards [finite su,finite sm,finite fields.2,finite reg.1,finite reg.2,eventually_eventually_nhds.mpr vals,eventually_eventually_nhds.mpr law] with y hu hm hw ha hd v l
    have cmt := (physical_director_commutes hu (hm.differentiableAt (by decide))
      (l.mono fun _ k=>⟨k.1,k.2.1⟩) l.self_of_nhds.2.2.1 l.self_of_nhds.2.2.2).1
    have aux := fun {form : LeafForm} {i j : ℝ} (S : ContDiffAt ℝ 2 form y)
      (i' : ∀ᶠ x in 𝓝 y,form x (m x)=i) (j' : ∀ᶠ x in 𝓝 y,form x (w x)=j) =>
        closed_on_commuting_pair (S.differentiableAt (by decide)) (hm.differentiableAt (by decide))
          (hw.differentiableAt (by decide)) i' j' cmt
    exact ⟨aux ha (v.mono fun _ k=>k.1) (v.mono fun _ k=>k.2.1),
      aux hd (v.mono fun _ k=>k.2.2.1) (v.mono fun _ k=>k.2.2.2.1)⟩
  have primitive (form : LeafForm) (sf : ContDiffAt ℝ ∞ form z)
      (cl : ∀ᶠ y in 𝓝 z,leafExterior form y (m y) (w y)=0) := physical_level_potential (a:=form) c cz sc si first sf
    (show ∀ᶠ y in 𝓝 z,∀ v h,fderiv ℝ u y v=0 → fderiv ℝ u y h=0 → leafExterior form y v h=0 from by
      filter_upwards [law,near,cl] with y l n e
      intro v h v0 h0
      rw [invariant_differential] at v0 h0
      exact closed_on_invariant_plane n l.1 l.2.1 e v h v0 h0)
  obtain ⟨T,t⟩:=primitive a reg.1 (both.mono fun _ h=>h.1)
  obtain ⟨S,k⟩:=primitive d reg.2 (both.mono fun _ h=>h.2)
  apply invert_director_readings (T:=T) (S:=S) regular su t.1 k.1
  filter_upwards [law,vals,t.2,k.2] with y l v t' k'
  obtain ⟨a1,a0,b0,b1,m0,w0⟩:=v
  exact ⟨l.1,l.2.1,(t' _ m0).trans a1,(t' _ w0).trans a0,
    (k' _ m0).trans b0,(k' _ w0).trans b1⟩
end
end Ericksen.Variable
