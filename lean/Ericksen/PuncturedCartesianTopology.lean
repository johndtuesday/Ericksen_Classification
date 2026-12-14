import Ericksen.RelativePuncturedPaths
import Ericksen.CartesianSurfaceAvoidance

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local MeasureTheory
open scoped unitInterval

/-- Two C¹ Cartesian representatives of punctured-space paths with the
same endpoints are homotopic keeping the endpoints fixed. A perturbation
of the straight homotopy vanishes on all four sides of the square. -/
theorem smooth_paths_homotopic_away {p : V} {x y : {z : V // z≠p}} (a b : Path x y)
    (f g : ℝ→V) (df : ContDiff ℝ 1 f) (dg : ContDiff ℝ 1 g)
    (fa : ∀ s : I,(a s).val=f s) (gb : ∀ s : I,(b s).val=g s) : a.Homotopic b := by
  let B:=fun z : ℝ×ℝ=>f z.2+z.1 • (g z.2-f z.2)
  let w:=fun z : ℝ×ℝ=>z.1*(1-z.1)*z.2*(1-z.2)
  let S:={z : ℝ×ℝ | w z≠0}
  have db : Differentiable ℝ B:=(df.differentiable le_rfl |>.comp differentiable_snd).add
    (differentiable_fst.smul (((dg.differentiable le_rfl).comp differentiable_snd).sub ((df.differentiable le_rfl).comp differentiable_snd)))
  have dw : Differentiable ℝ w:=((differentiable_fst.mul ((differentiable_const 1).sub differentiable_fst)).mul differentiable_snd).mul
    ((differentiable_const 1).sub differentiable_snd)
  obtain ⟨v,good⟩:=(weighted_surface_avoidance S B w p db.differentiableOn dw.differentiableOn (fun _ h=>h)).exists
  let K:=fun z : ℝ×ℝ=>B z+w z • v
  have f0 : f 0=x.val:=(fa 0).symm.trans (congrArg Subtype.val a.source)
  have f1 : f 1=y.val:=(fa 1).symm.trans (congrArg Subtype.val a.target)
  have g0 : g 0=x.val:=(gb 0).symm.trans (congrArg Subtype.val b.source)
  have g1 : g 1=y.val:=(gb 1).symm.trans (congrArg Subtype.val b.target)
  have e0 (s : ℝ) : K (0,s)=f s:=by simp [K,B,w]
  have e1 (s : ℝ) : K (1,s)=g s:=by simp [K,B,w]
  have l0 (t : ℝ) : K (t,0)=x.val:=by simp [K,B,w,f0,g0]
  have l1 (t : ℝ) : K (t,1)=y.val:=by simp [K,B,w,f1,g1]
  let H:=fun z : I×I=>K ((z.1:ℝ),(z.2:ℝ))
  apply homotopic_of_cartesian_square a b H
  · exact (db.continuous.add (dw.continuous.smul continuous_const)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  · intro z;change K ((z.1:ℝ),(z.2:ℝ))≠p
    by_cases ht : (z.1:ℝ)=0
    · rw [ht,e0,←fa];exact (a z.2).2
    by_cases hT : (z.1:ℝ)=1
    · rw [hT,e1,←gb];exact (b z.2).2
    by_cases hs : (z.2:ℝ)=0
    · rw [hs,l0];exact x.2
    by_cases hS : (z.2:ℝ)=1
    · rw [hS,l1];exact y.2
    apply good;exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm hT))) hs) (sub_ne_zero.mpr (Ne.symm hS))
  · intro s;exact (e0 s).trans (fa s).symm
  · intro s;exact (e1 s).trans (gb s).symm
  · intro t;exact l0 t
  · intro t;exact l1 t

/-- Cartesian three-space with any one point removed is simply connected.
Both paths in the defining relative homotopy statement may be arbitrary
continuous paths. -/
theorem punctured_cartesian_simply_connected (p : V) : SimplyConnectedSpace {y : V // y≠p} := by
  apply simply_connected_iff_paths_homotopic'.mpr
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have conn : IsPathConnected {y : V | y≠p}:=isPathConnected_compl_singleton_of_one_lt_rank rank p
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp conn,?_⟩
  intro x y a b
  obtain ⟨f,A,df,fa,hA⟩:=smooth_punctured_path_representative a
  obtain ⟨g,B,dg,gb,hB⟩:=smooth_punctured_path_representative b
  exact hA.trans ((smooth_paths_homotopic_away A B f g df dg fa gb).trans hB.symm)

end
end Ericksen.Plane.Dilation
