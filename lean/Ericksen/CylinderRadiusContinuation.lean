import Ericksen.PlaneCylinderAnalyticContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Squared Cartesian distance to the standard cylindrical axis. -/
def transverseSquare (x : V) : ℝ := (x 0)^2+(x 1)^2

/-- The signed radial identity of Family 3 continues throughout an analytic
Cartesian region, including axes where neither angular chart is available. -/
theorem cylinder_square_continuation {c : Chart} (g h : Motion) {A C k δ a b : ℝ}
    (vol : A*(k*b-δ*a)=1) {U : Set V} (conn : IsPreconnected U) {v : V}
    (live : 0<v 0 ∧ 0<A*(v 0)^2+C) (sv : F3.source v∈U)
    (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (seed : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    ∀ x∈U,transverseSquare (h.undo (placed c (g.act x)))=A*transverseSquare x+C := by
  let f:=Family.cylinderCylinder A C k δ a b vol
  let F:=h.undo ∘ placed c ∘ g.act
  have ar (x:V) : AnalyticAt ℝ transverseSquare x:=
    (((ContinuousLinearMap.proj 0 : V→L[ℝ]ℝ).analyticAt _).pow 2).add (((ContinuousLinearMap.proj 1 : V→L[ℝ]ℝ).analyticAt _).pow 2)
  have af (x:V) (hx:x∈U) : AnalyticAt ℝ F x:=
    (((Cartesian.linear h.Q.transpose).analyticAt _).comp (analyticAt_id.sub analyticAt_const)).comp
      ((an x hx).comp (((Cartesian.linear g.Q).analyticAt _).add analyticAt_const))
  have ls : AnalyticOnNhd ℝ (transverseSquare ∘ F) U:=fun x hx=>(ar _).comp (af x hx)
  have rs : AnalyticOnNhd ℝ (fun x=>A*transverseSquare x+C) U:=fun x _=>(analyticAt_const.mul (ar x)).add analyticAt_const
  apply ls.eqOn_of_preconnected_of_eventuallyEq rs conn sv
  rw [←F3.source_map_nhds v live.1,Filter.EventuallyEq,Filter.eventually_map]
  have square (r θ z:ℝ) : transverseSquare (cyl r θ z)=r^2:=by
    dsimp [transverseSquare,cyl];linear_combination r^2*(Real.sin_sq_add_cos_sq θ)
  filter_upwards [seed,((continuous_const.mul ((continuous_apply 0).pow 2)).add continuous_const).continuousAt (lt_mem_nhds live.2)] with t eq pos
  have row : F (F3.source t)=f.current t:=(congrArg h.undo eq).trans (h.undo_act _)
  change transverseSquare (F (F3.source t))=A*transverseSquare (cyl _ _ _)+C
  rw [row,square];change transverseSquare (cyl _ _ _) = _
  rw [square,Real.sq_sqrt pos.le]

/-- A nonnegative affine function of cylindrical squared radius with nonzero
slope can vanish inside an open set only on its axis. The derivative along
a transverse scaling gives the assertion without differentiating a square root. -/
theorem regular_cylinder_square_positive {U : Set V} (op : IsOpen U) {A C : ℝ} (nz : A≠0)
    (nonneg : ∀ x∈U,0≤A*transverseSquare x+C) {x : V} (hx : x∈U) (off : 0<transverseSquare x) :
    0<A*transverseSquare x+C := by
  by_contra! no
  have zero:=le_antisymm no (nonneg x hx)
  let ray (s:ℝ):V:=![(1+s)*x 0,(1+s)*x 1,x 2]
  have ct : Continuous ray:=by apply continuous_pi;intro i;fin_cases i <;> dsimp [ray] <;> fun_prop
  have at0 : ray 0=x:=by ext i;fin_cases i <;> simp [ray]
  let p (s:ℝ):=A*((1+s)^2)*transverseSquare x+C
  have localMin : IsLocalMin p 0:=by
    filter_upwards [ct.continuousAt.eventually (at0.symm ▸ op.mem_nhds hx)] with s hs
    have h:=nonneg _ hs
    change p 0≤p s
    have val : p 0=0:=by simpa [p] using zero
    rw [val];dsimp [p,transverseSquare];dsimp [transverseSquare,ray] at h;linear_combination h
  have der : HasDerivAt p (2*A*transverseSquare x) 0:=by
    have e:=((((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).const_mul A).mul_const (transverseSquare x)
    convert e.add_const C using 1 <;> simp [p,id] <;> ring <;> simp
  have eq:=der.deriv.symm.trans localMin.deriv_eq_zero
  exact (mul_ne_zero (mul_ne_zero (by norm_num) nz) off.ne') eq
end
end Ericksen.Variable
