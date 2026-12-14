import Ericksen.CalibratedScrewLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Source radius read from a pure rotation's actual squared velocity. -/
def pureSourceRadius (s : Generator 0) (x : V) :=
  Real.sqrt (speedSq s x/dot s.spin s.spin)

/-- Material Gram field in the cylindrical orthonormal directions measured
at the point of evaluation. The directions are allowed to move with the point. -/
def movingPureGram {d : V} (f : BasedFrame d) (s : Generator 0) (x : V) : Mat :=
  let D := screwBasis s (screwTangentialVelocity s x (pureSourceRadius s x))
  fun i j => sourceGram f D x i j

/-- The radius read from the squared physical speed is the unique positive
radius at any point with such a speed measurement. -/
theorem pure_source_radius_readback (s : Generator 0) {x : V} {r : ℝ} (ns : s.spin≠0)
    (pr : 0<r) (speed : speedSq s x=r^2*dot s.spin s.spin) :
    pureSourceRadius s x=r := by
  have ng : dot s.spin s.spin≠0 := fun h => ns (dotProduct_self_eq_zero.mp h)
  rw [pureSourceRadius,speed,mul_div_cancel_right₀ _ ng,Real.sqrt_sq pr.le]

/-- At an off-axis marked point the moving Gram field varies continuously,
computed from the original Cartesian derivative and the actual spin field. -/
theorem moving_pure_gram_continuous {d : V} (m : RotationMark d) :
    ContinuousAt (movingPureGram m.frame m.source) m.frame.chart.base.coords := by
  let f := m.frame
  let s := m.source
  let x := f.chart.base.coords
  let G := dot s.spin s.spin
  have cs : Continuous s.field := by
    change Continuous (fun x : V => (0:ℝ) • x+s.rotation x+s.translation)
    simp only [zero_smul,zero_add]; fun_prop
  have speed : Continuous (speedSq s) := by
    change Continuous (fun u : V => ∑ j,s.field u j*s.field u j)
    exact continuous_finset_sum _ fun j _ => ((continuous_apply j).comp cs).mul ((continuous_apply j).comp cs)
  have rad : Continuous (pureSourceRadius s) := Real.continuous_sqrt.comp (speed.div_const _)
  have Gpos : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => m.sourceSpin (dotProduct_self_eq_zero.mp e.symm))
  have nz : 0<speedSq s x := lt_of_le_of_ne (Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_self_nonneg (s.field x i))
    (fun e => m.sourceOff (dotProduct_self_eq_zero.mp e.symm))
  have nr : pureSourceRadius s x≠0 := (Real.sqrt_pos.mpr (div_pos nz Gpos)).ne'
  have smooth : ContDiffAt ℝ 2 (placed f.chart) x :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  have grad := (smooth.fderiv_right (m:=1) (by norm_num)).continuousAt
  have cv : ContinuousAt (fun y => screwTangentialVelocity s y (pureSourceRadius s y)) x :=
    (rad.continuousAt.inv₀ nr).smul (cs.continuousAt.sub continuousAt_const)
  let D := fun y => screwBasis s (screwTangentialVelocity s y (pureSourceRadius s y))
  have row (i : Fin 3) : ContinuousAt (fun y => D y i) x := by
    fin_cases i
    · exact continuousAt_const.smul (s.rotation.continuous.continuousAt.comp cv)
    · exact continuousAt_const.smul cv
    · exact continuousAt_const
  apply continuousAt_pi.mpr;intro i;apply continuousAt_pi.mpr;intro j
  change ContinuousAt (fun y => dotProduct (fderiv ℝ (placed f.chart) y (D y i)) (fderiv ℝ (placed f.chart) y (D y j))) x
  have ev (n : Fin 3) : ContinuousAt (fun y => (fderiv ℝ (placed f.chart) y) (D y n)) x :=
    isBoundedBilinearMap_apply.continuous.continuousAt.comp (grad.prodMk (row n))
  have term (n : Fin 3) := ((continuous_apply n).continuousAt.comp (ev i)).mul
    ((continuous_apply n).continuousAt.comp (ev j))
  simpa only [dotProduct,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)

/-- Near any originally marked cylinder the Gram in the actual moving
cylindrical directions is constant. All nearby charts are rebased from
the given placement, and both physical force slopes are retained. -/
theorem cylinder_moving_gram_germ {d : V} (m : RotationMark d) (model : MarkedCylinder m.frame.chart) :
    movingPureGram m.frame m.source =ᶠ[𝓝 m.frame.chart.base.coords]
      fun _ => movingPureGram m.frame m.source m.frame.chart.base.coords := by
  classical
  let f := m.frame
  let s := m.source
  let t := m.target
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let k := forceSlope (placed f.chart) s f.chart.base.coords
  let l := forceSlope (inverseCoord f.chart) t f.point
  let Vg := movingPureGram f s
  obtain ⟨B,_,bound⟩ := at_most_three_screw_limit_blocks m.positive m.simple G H k l
  obtain ⟨sf,tf⟩ := slopes_on_rebase f s t m.motionMatch
  have near : Tendsto (placed f.chart) (𝓝 f.chart.base.coords) (𝓝 f.point) :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  have cf (a : Generator 0) : Continuous a.field := by
    change Continuous (fun x : V => (0:ℝ) • x+a.rotation x+a.translation)
    simp only [zero_smul,zero_add]; fun_prop
  have nonzero := (cf s).continuousAt.eventually_ne m.sourceOff
  have tn := near.eventually ((cf t).continuousAt.eventually_ne m.targetOff)
  have Gpos : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => m.sourceSpin (dotProduct_self_eq_zero.mp e.symm))
  have hit : ∀ᶠ x in 𝓝 f.chart.base.coords,Vg x∈B := by
    filter_upwards [based_meridian_rebase f,cylinder_rebase_near model,nonzero,tn,
      eventually_eventually_nhds.mpr m.motionMatch,sf,near.eventually tf] with x re cyl ns nt mov ks ls
    obtain ⟨hx,g,chart,_⟩ := re
    have base : g.chart.base.coords=x := by rw [chart];rfl
    have point : g.point=placed f.chart x := by unfold BasedFrame.point;rw [chart];rfl
    have push : forwardMatch g s t := by unfold forwardMatch; rw [chart];exact mov
    let n : RotationMark d := ⟨g,s,t,m.positive,m.simple,m.sourceSpin,m.targetSpin,m.sourcePure,m.targetPure,
      base ▸ ns,point ▸ nt,push⟩
    obtain ⟨c⟩ : Nonempty (MarkedCylinder g.chart) := chart ▸ cyl hx
    let r := pureSourceRadius s x
    have nz : 0<speedSq s x := lt_of_le_of_ne (Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_self_nonneg (s.field x i))
      (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
    have pr : 0<r := Real.sqrt_pos.mpr (div_pos nz Gpos)
    have speed : speedSq s g.chart.base.coords=r^2*G := by
      rw [base,show r^2=speedSq s x/G from Real.sq_sqrt (div_pos nz Gpos).le,div_mul_cancel₀ _ Gpos.ne']
    have physical : cylinderWitnessMark d G H k l (normMark g t r) :=
      ⟨g,s,t,r,pr,m.sourceSpin,m.targetSpin,rfl,rfl,m.sourcePure,m.targetPure,push,speed,
        by rw [chart];exact ks,by unfold BasedFrame.point;rw [chart];exact ls,rfl,⟨c⟩⟩
    have same := cylinder_physical_gram n c pr speed
    have cf : physicalScrewGram g s r=Vg x := by
      unfold physicalScrewGram Vg movingPureGram sourceGram;rw [base,chart];rfl
    rw [←cf]; exact (same.symm ▸ bound _ physical)
  let a := Vg f.chart.base.coords
  have excluded : {u : Mat | u∉B.erase a} ∈ 𝓝 a :=
    (B.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have close := (moving_pure_gram_continuous m).eventually excluded
  filter_upwards [hit,close] with x hx near
  change Vg x=a
  exact Classical.byContradiction (fun h => near (Finset.mem_erase.mpr ⟨h,hx⟩))

end
end Ericksen.Plane.CylinderModes
