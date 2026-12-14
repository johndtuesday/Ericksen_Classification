import Ericksen.DirectorSimilarityCurl

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Compatibility Matrix

/-- The similarity derivative of the Cartesian divergence of a co-rotating director. -/
theorem director_similarity_div (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) :
    along Y.field (vectorDiv e) x = -vectorDiv e x := by
  have ent (i : Fin 3) : DifferentiableAt ℝ (fun z=>chartJac e z i i) x :=
    (((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  change along Y.field (fun y=>∑ i,chartJac e y i i) x=_
  have sum : along Y.field (fun y=>∑ i,chartJac e y i i) x=∑ i,along Y.field (fun y=>chartJac e y i i) x := by
    simp only [along,fderiv_sum (fun i _=>ent i),ContinuousLinearMap.sum_apply]
  rw [sum]; simp only [director_similarity_jac_rate Y reg moves]
  exact (director_similarity_axial_trace Y.spin (chartJac e x)).2

/-- The projector divergence is C¹ at a C² director mark. -/
theorem director_force_regular {e : V → V} {x : V} (reg : ContDiffAt ℝ 2 e x) :
    ContDiffAt ℝ 1 (divergence (Tilt.tensor e e)) x := by
  apply contDiffAt_pi.mpr; intro i
  exact ContDiffAt.sum fun j _=>
    (((contDiffAt_pi.mp reg i).mul (contDiffAt_pi.mp reg j)).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const

/-- The projector force co-rotates with weight minus one. -/
theorem director_similarity_force (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) :
    Tilt.dir Y.field (divergence (Tilt.tensor e e)) x =
      Y.rotation (divergence (Tilt.tensor e e) x)-divergence (Tilt.tensor e e) x := by
  have de := reg.differentiableAt (by decide)
  have dj := (reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dt : DifferentiableAt ℝ (vectorDiv e) x :=
    DifferentiableAt.sum fun i _=>
      (((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have split : divergence (Tilt.tensor e e) =ᶠ[𝓝 x] fun y=>Tilt.dir e e y+vectorDiv e y • e y := by
    filter_upwards [reg.eventually (by decide)] with y hy
    exact Tilt.tensor_force e e (hy.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  have fixed := director_similarity_jet Y reg moves (e x)
  rw [(dj.hasFDerivAt.clm_apply (hasFDerivAt_const (e x) x)).fderiv] at fixed
  change fderiv ℝ e x 0 + _ = _ at fixed
  rw [map_zero,zero_add,map_add] at fixed
  change fderiv ℝ (fderiv ℝ e) x (Y.field x) (e x) = Y.rotation (fderiv ℝ e x (e x)) - (fderiv ℝ e x (e x) + fderiv ℝ e x (Y.rotation (e x))) at fixed
  have accel : Tilt.dir Y.field (Tilt.dir e e) x=Y.rotation (Tilt.dir e e x)-Tilt.dir e e x := by
    change fderiv ℝ (fun z=>fderiv ℝ e z (e z)) x (Y.field x)=_
    rw [(dj.hasFDerivAt.clm_apply de.hasFDerivAt).fderiv]
    change fderiv ℝ e x (Tilt.dir Y.field e x) + fderiv ℝ (fderiv ℝ e) x (Y.field x) (e x)=_
    rw [moves.self_of_nhds,fixed]; unfold Tilt.dir; abel
  rw [show Tilt.dir Y.field (divergence (Tilt.tensor e e)) x = _ from
      DFunLike.congr_fun (split.fderiv_eq (𝕜:=ℝ)) (Y.field x),split.self_of_nhds]
  change Tilt.dir Y.field (fun y=>Tilt.dir e e y+vectorDiv e y • e y) x=_
  rw [Tilt.dir_add Y.field (Tilt.dir e e) (fun y=>vectorDiv e y • e y) (dj.clm_apply de) (dt.smul de),Tilt.dir_smul _ _ _ dt de,
    director_similarity_div Y reg moves,moves.self_of_nhds,accel,map_add,map_smul,neg_smul]
  dsimp only; module

/-- For the genuine local pressure of a co-rotating C² director, the force
reading on the similarity generator has a single value on a neighborhood. -/
theorem director_force_slope_constant (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (potential : ∃ p,pressureBalances (Tilt.tensor e e) p x) :
    (fun y=>dot (divergence (Tilt.tensor e e) y) (Y.field y)) =ᶠ[𝓝 x]
      fun _=>dot (divergence (Tilt.tensor e e) x) (Y.field x) := by
  obtain ⟨p,bal⟩ := potential
  let f:=divergence (Tilt.tensor e e)
  let k:=along Y.field p
  have kr : k =ᶠ[𝓝 x] fun y=>dot (f y) (Y.field y) :=
    (pressure_reads_force bal).mono fun y hy=>hy.2 _
  have flat : ∀ᶠ z in 𝓝 x,HasFDerivAt k (0 : V →L[ℝ] ℝ) z := by
    filter_upwards [reg.eventually (by decide),moves.eventuallyEq_nhds,eventually_eventually_nhds.mpr bal] with z rz mz bz
    have pr:=director_pressure_regular rz bz
    have df:=(director_force_regular rz).differentiableAt le_rfl
    have dk : DifferentiableAt ℝ k z := ((pr.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply
      (similarity_field_derivative Y z).differentiableAt
    apply dk.hasFDerivAt.congr_fderiv; ext v
    let B := fun _ : V=>v
    have read : along B p =ᶠ[𝓝 z] fun y=>dot (f y) v := (pressure_reads_force bz).mono fun y h=>h.2 v
    have deriv := Tilt.dot_derivative Y.field f B df (differentiableAt_const _)
    have fr : Tilt.dir Y.field f z=Y.rotation (f z)-f z:=director_similarity_force Y rz mz
    rw [fr,show Tilt.dir Y.field B z=0 by simp [Tilt.dir,B]] at deriv
    have br : bracket B Y.field z=v+Y.rotation v:=by simp [bracket,B,(similarity_field_derivative Y z).fderiv]
    have commute := commutes_on_scalar B Y.field p z pr (differentiableAt_const _) (similarity_field_derivative Y z).differentiableAt
    rw [Tilt.along_eq read,show along Y.field (fun y=>dot (f y) v) z=_ from deriv,br,
      (pressure_reads_force bz).self_of_nhds.2] at commute
    change along B k z-(dotProduct (_-_) v + dotProduct _ 0)=dotProduct (f z) (v+_) at commute
    rw [sub_dotProduct,dotProduct_zero,add_zero,dotProduct_add] at commute
    have sk:=Y.skew (f z) v
    change dotProduct _ _+dotProduct _ _=0 at sk
    change along B k z=0; linarith only [commute,sk]
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp flat
  filter_upwards [Metric.ball_mem_nhds x hr,kr] with y hy eq
  exact eq.symm.trans ((isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (f:=k) (convex_ball _ _).isPreconnected
    (fun z hz=>(sub hz).differentiableAt.differentiableWithinAt) (fun {z} hz=>(sub hz).fderiv)
    hy (mem_ball_self hr)).trans kr.self_of_nhds)

end
end Ericksen.Plane.Dilation
