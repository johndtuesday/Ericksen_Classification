import Ericksen.PhysicalNonnullPole
import Ericksen.ProperLeafEuler
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Pull a developed differential back through an actual analytic coordinate
inverse. This identity is valid at every point of the open source. -/
theorem pole_inverse_scalar_chain {K : PartialHomeomorph V V} {p : V} {a : V → ℝ}
    (src : p∈K.source) (fw : AnalyticAt ℝ (K : V → V) p) (back : AnalyticAt ℝ K.symm (K p))
    (reg : DifferentiableAt ℝ a p) (v : V) :
    fderiv ℝ (a ∘ K.symm) (K p) (fderiv ℝ (K : V → V) p v)=fderiv ℝ a p v := by
  have da : DifferentiableAt ℝ (a ∘ K.symm) (K p) :=
    (by simpa only [K.left_inv src] using reg : DifferentiableAt ℝ a (K.symm (K p))).comp _ back.differentiableAt
  have germ : (a ∘ K.symm) ∘ K =ᶠ[𝓝 p] a := by
    filter_upwards [K.open_source.mem_nhds src] with t ht
    simp only [Function.comp_apply,K.left_inv ht]
  have j:=DFunLike.congr_fun (germ.fderiv_eq (𝕜:=ℝ)) v
  rwa [fderiv_comp p da fw.differentiableAt,ContinuousLinearMap.comp_apply] at j

/-- A physical reading of weight w becomes a Cartesian Euler reading of
weight minus w on the developed germ. -/
theorem pole_transfer_weight {p : V} {X : V → V} {K : PartialHomeomorph V V} {a : V → ℝ} {w : ℝ}
    (src : p∈K.source) (fw : AnalyticAt ℝ (K : V → V) p) (back : AnalyticAt ℝ K.symm (K p))
    (reg : AnalyticAt ℝ a p)
    (center : ∀ᶠ y in 𝓝 p,fderiv ℝ (K : V → V) y (X y)= ![0,-(K y) 1,-(K y) 2])
    (law : ∀ᶠ y in 𝓝 p,along X a y=w*a y) :
    AnalyticAt ℝ (a ∘ K.symm) (K p) ∧ ∀ᶠ z in 𝓝 (K p),
      fderiv ℝ (a ∘ K.symm) z (![0,z 1,z 2] : V)= -w*(a ∘ K.symm) z := by
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  refine ⟨(by simpa only [K.left_inv src] using reg : AnalyticAt ℝ a (K.symm (K p))).comp back,?_⟩
  filter_upwards [K.open_target.mem_nhds (K.map_source src),back.eventually_analyticAt,
    lim.eventually (fw.eventually_analyticAt.and (reg.eventually_analyticAt.and (center.and law)))] with z hz az h
  let y:=K.symm z
  have hit : K y=z:=K.right_inv hz
  have J:=pole_inverse_scalar_chain (K.symm.map_source hz) h.1 (by simpa only [K.right_inv hz] using az) h.2.1.differentiableAt (X y)
  rw [h.2.2.1,K.right_inv hz] at J
  have opp : (![0,-z 1,-z 2] : V)= -(![0,z 1,z 2] : V) := by funext k;fin_cases k <;> simp
  rw [opp,map_neg] at J
  change fderiv ℝ _ z _= -w*a y
  have rate : fderiv ℝ a (K.symm z) (X y)=w*a y := h.2.2.2
  linear_combination -J-rate

/-- Physical velocity in a developed coordinate is its principal-time
derivative divided by the derivative of the new clock. -/
def properMaterialVelocity (n : Fin 3) (h : ℝ → ℝ) (K : PartialHomeomorph V V) (k : Fin 3) :=
  (fun y : V=>pd n (fun z=>(K z) k) y/h (y n)) ∘ K.symm

/-- Because the physical proper field commutes with the normal coordinate,
differentiating a weight-minus-one coordinate in time preserves its weight. -/
theorem pole_normal_weight {X : V → V} {a : V → ℝ} {n : Fin 3} {p : V}
    (reg : AnalyticAt ℝ a p) (dx : DifferentiableAt ℝ X p) (comm : pd n X p=0)
    (rate : along X a =ᶠ[𝓝 p] fun y=> -a y) :
    along X (pd n a) p= -pd n a p := by
  have j:=commutes_on_scalar X (fun _=>basisVector n) a p (reg.contDiffAt (n:=2)) dx (differentiableAt_const _)
  have b : bracket X (fun _=>basisVector n) p=0 := by
    unfold bracket; rw [fderiv_const]; change 0-pd n X p=0;rw [comm,sub_zero]
  rw [b,map_zero,sub_eq_zero] at j
  exact j.trans ((pd_congr rate n).trans (by simp [pd,fderiv_neg]))

/-- Both spatial entries of the actual chart velocity satisfy the
degree-one Cartesian Euler equation on a neighborhood in the developed chart. -/
theorem centered_pole_velocity_euler {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K)
    {k : Fin 3} (spatial : k≠0) :
    let Vc:=properMaterialVelocity n h K k
    AnalyticAt ℝ Vc (K p) ∧ ∀ᶠ z in 𝓝 (K p),fderiv ℝ Vc z (![0,z 1,z 2] : V)=Vc z := by
  intro Vc
  obtain ⟨_,src,fw,back,_,_,_,_,ah,_,time,rows⟩:=chart
  let a:=fun z : V=>(K z) k
  have an : AnalyticAt ℝ a p := (ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _ |>.comp fw
  have coord : along X a =ᶠ[𝓝 p] fun z=> -a z := by
    filter_upwards [fw.eventually_analyticAt,rows] with y af r
    have c:=congrFun r.2.2.1 k
    change fderiv ℝ a y (X y)=_
    rw [(hasFDerivAt_pi'.mp af.differentiableAt.hasFDerivAt k).fderiv]
    fin_cases k <;> simp_all [a]
  let H:=fun y : V=>h (y n)
  have ph:=time.self_of_nhds.1
  have ah' : AnalyticAt ℝ H p:=ah.comp (f:=(ContinuousLinearMap.proj n : V →L[ℝ] ℝ)) ((ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt p)
  have ar:= (null_partial_analytic an n).div ah' ph.ne'
  have zero : ∀ᶠ y in 𝓝 p,along X (fun z=>pd n a z/H z) y= (-1)*(pd n a y/H y) := by
    filter_upwards [phys.2.2,phys.2.1.eventually_analyticAt,an.eventually_analyticAt,
      ((continuous_apply n).continuousAt (x:=p)).tendsto.eventually (ah.eventually_analyticAt.and time),
      eventually_eventually_nhds.mpr coord] with y hy ay ac th near
    have w:=pole_normal_weight ac ay.differentiableAt hy.2.2.1 near
    have v:=pole_scaled_tangent th.1.differentiableAt (null_partial_analytic ac n).differentiableAt th.2.1.ne' hy.2.1
    change fderiv ℝ _ y (X y)=_
    rw [v];change along X (pd n a) y/h (y n)=_;rw [w];ring
  obtain ⟨av,dv⟩:=pole_transfer_weight src fw back ar (rows.mono fun _ r=>r.2.2.1) zero
  exact ⟨av,dv.mono fun z hz=>by simpa using hz⟩

end
end Ericksen.OneTwist
