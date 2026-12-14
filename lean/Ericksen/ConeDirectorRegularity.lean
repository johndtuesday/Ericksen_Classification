import Ericksen.ConeShellWork
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- A continuous choice of unit director of a regular measured line
projector inherits its differentiability order. Projection of the marked
director fixes its sign on a single neighborhood. -/
theorem cone_director_regularity {Q : V→Mat} {n : V→V} {x : V} {j : WithTop ℕ∞}
    (sm : ∀ a b,ContDiffAt ℝ j (fun y=>Q y a b) x) (ct : ContinuousAt n x)
    (line : ∀ᶠ q in 𝓝 x,Q q=vecMulVec (n q) (n q) ∧ dot (n q) (n q)=1) :
    ContDiffAt ℝ j n x := by
  let Y:=fun q=>(Q q).mulVec (n x)
  let a:=fun q=>dot (n q) (n x)
  have cy : ContDiffAt ℝ j Y x:=contDiffAt_pi.mpr fun i=>ContDiffAt.sum (s:=Finset.univ) fun b _=>(sm i b).mul contDiffAt_const
  have ca : ContinuousAt a x:=by
    have t (i : Fin 3):=(continuousAt_pi.mp ct i).mul (continuousAt_const (y:=n x i))
    simpa only [a,dot,Fin.sum_univ_three] using ((t 0).add (t 1)).add (t 2)
  have pos : ∀ᶠ q in 𝓝 x,0<a q:=ca.eventually (eventually_gt_nhds (show 0<a x by change 0<dot (n x) (n x);rw [line.self_of_nhds.2];norm_num))
  have geom : ∀ᶠ q in 𝓝 x,Y q=a q • n q ∧ dot (Y q) (Y q)=(a q)^2:=by
    filter_upwards [line] with q ⟨dy,u⟩
    have eq : Y q=a q • n q:=by dsimp [Y,a];rw [dy,line_dyad_action]
    refine ⟨eq,?_⟩;rw [eq];change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (n q) (n q)=1 from u];simp [pow_two]
  have dotReg : ContDiffAt ℝ j (fun y=>dot (Y y) (Y y)) x:=ContDiffAt.sum (s:=Finset.univ) fun i _=>(contDiffAt_pi.mp cy i).mul (contDiffAt_pi.mp cy i)
  have nonzero : dot (Y x) (Y x)≠0:=geom.self_of_nhds.2 ▸ pow_ne_zero _ pos.self_of_nhds.ne'
  have length:=dotReg.sqrt nonzero
  apply ((length.inv (Real.sqrt_ne_zero'.mpr (geom.self_of_nhds.2 ▸ sq_pos_of_pos pos.self_of_nhds))).smul cy).congr_of_eventuallyEq
  filter_upwards [geom,pos] with q h s
  change n q=(Real.sqrt (dot (Y q) (Y q)))⁻¹ • Y q
  rw [h.2,Real.sqrt_sq s.le,h.1,smul_smul,inv_mul_cancel₀ s.ne',one_smul]

/-- The physical radius is smooth to every finite order away from its
center. No regularity at the vertex enters the angular argument. -/
theorem cone_radius_smooth {c x : V} {j : WithTop ℕ∞} (p : 0<coneRadius c x) :
    ContDiffAt ℝ j (coneRadius c) x := by
  have d : ContDiffAt ℝ j (fun y : V=>y-c) x:=contDiffAt_id.sub contDiffAt_const
  have sq : ContDiffAt ℝ j (fun y=>dot (y-c) (y-c)) x:=ContDiffAt.sum (s:=Finset.univ) fun i _=>(contDiffAt_pi.mp d i).mul (contDiffAt_pi.mp d i)
  exact sq.sqrt (Real.sqrt_pos.mp p).ne'

/-- The measured divergence provides three derivatives of k from four
of the director. This supplies the regularity used to commute the last
column of the angular table, even though the ruling frame starts in C². -/
theorem cone_shell_work_regularity {n T : V→V} {k : V→ℝ} {c x : V}
    (pos : 0<coneRadius c x) (sn : ContDiffAt ℝ 4 n x) (st : ContDiffAt ℝ 2 T x)
    (read : k =ᶠ[𝓝 x] vectorDiv n) :
    let r:=coneRadius c;let v:=fun q=>r q • T q;let m:=fun q=>r q • n q
    let K:=fun q=>r q*k q;let B:=fun q=> -r q*dot (Tilt.dir n n q) (T q)
    ContDiffAt ℝ 3 K x ∧ ContDiffAt ℝ 2 B x ∧ ContDiffAt ℝ 2 v x ∧ DifferentiableAt ℝ m x := by
  intro r v m K B
  have sk : ContDiffAt ℝ 3 k x:=by
    apply ContDiffAt.congr_of_eventuallyEq _ read
    exact ContDiffAt.sum (s:=Finset.univ) fun i _=>((contDiffAt_pi.mp sn i).fderiv_right (m:=3) (by decide)).clm_apply contDiffAt_const
  have n2:=sn.of_le (by decide : (2:WithTop ℕ∞)≤4)
  have d:= (sn.fderiv_right (m:=2) (by decide)).clm_apply n2
  have dotReg : ContDiffAt ℝ 2 (fun q=>dot (Tilt.dir n n q) (T q)) x:=ContDiffAt.sum (s:=Finset.univ) fun i _=>(contDiffAt_pi.mp d i).mul (contDiffAt_pi.mp st i)
  exact ⟨(cone_radius_smooth pos).mul sk,(cone_radius_smooth pos).neg.mul dotReg,(cone_radius_smooth pos).smul st,((cone_radius_smooth pos).smul n2).differentiableAt (by decide)⟩

end
end Ericksen.Repeated
