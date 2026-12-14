import Ericksen.NullLapseEnergy
import Ericksen.NullMaterialSource
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The signed quadratic expression in the height reading, in developed
or material coordinates. -/
def nullHeightBalance (U C v : V → ℝ) (s : ℝ) (y : V) := U y-2*C y+s*(v y*v y)

/-- The signed height balance has its ordinary product-rule derivative. -/
theorem null_balance_jet {U C v : V → ℝ} {y : V} (a : AnalyticAt ℝ U y)
    (b : AnalyticAt ℝ C y) (c : AnalyticAt ℝ v y) (s : ℝ) (i : Fin 3) :
    AnalyticAt ℝ (nullHeightBalance U C v s) y ∧
      pd i (nullHeightBalance U C v s) y=pd i U y-2*pd i C y+s*(2*v y*pd i v y) := by
  refine ⟨(a.sub (analyticAt_const.mul b)).add (analyticAt_const.mul (c.mul c)),?_⟩
  have f:= (a.differentiableAt.hasFDerivAt.sub (b.differentiableAt.hasFDerivAt.const_mul 2)).add
    ((c.differentiableAt.hasFDerivAt.mul c.differentiableAt.hasFDerivAt).const_mul s)
  change fderiv ℝ (fun z=>U z-2*C z+s*(v z*v z)) y (basisVector i)=_
  rw [f.fderiv]
  change pd i U y-2*pd i C y+s*(v y*pd i v y+v y*pd i v y)=_
  ring

/-- The squared lapse energy is analytic wherever all principal log lengths are analytic. -/
theorem null_lapse_energy_analytic {L : Fin 3 → V → ℝ} {p : V} (reg : ∀ i,AnalyticAt ℝ (L i) p)
    (i j : Fin 3) : AnalyticAt ℝ (nullLapseEnergy L i j) p := by
  have component (m : Fin 3) : AnalyticAt ℝ (netLapseForm L 1 m) p := by
    unfold netLapseForm;rw [funext (netD_eq L m _)]
    exact (reg m).neg.rexp'.mul (null_partial_analytic (reg 1).rexp' m)
  exact (((component i).pow 2).add ((component j).pow 2)).neg

/-- Unit-weight equation (P) forces the material height balance to have
zero derivative along each principal leaf coordinate. -/
theorem physical_null_balance_stationary {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {t : V} {Z w : V → ℝ} {k : ℝ → ℝ} {K : PartialHomeomorph V V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (reg : ∀ i,AnalyticAt ℝ (L i) F.base.coords) (ch : isMovingMiddlePoleChart L t F.base.coords Z K)
    (aw : AnalyticAt ℝ w (K F.base.coords)) (ak : AnalyticAt ℝ k (K F.base.coords 0))
    (meas : nullHeightReadings L t Z K w k (K F.base.coords)) :
    let h:=(pd 2 w) ∘ K
    ∀ᶠ y in 𝓝 F.base.coords,∀ i : Fin 3,i≠1 →
      pd i (nullHeightBalance (nullLapseEnergy L 0 2) (pd 1 h) h 1) y=0 := by
  intro h
  have ah : AnalyticAt ℝ h F.base.coords := (null_partial_analytic aw 2).comp ch.2.2.1
  have akt : AnalyticAt ℝ k (F.base.coords 1) := by simpa only [ch.1] using ak
  have m:=null_material_height_evolution (l:=netLapse L 1) (reg 1).rexp' ah akt (null_shape_rate_analytic reg)
    (physical_null_height_gradient pos inj net reg ch aw meas) (null_material_lapse_transport ch meas)
  filter_upwards [physical_null_energy_evolution pos net,m,
    (null_lapse_energy_analytic reg 0 2).eventually_analyticAt,ah.eventually_analyticAt] with y en hv a b
  intro i hi
  rw [(null_balance_jet a (null_partial_analytic b 1) b 1 i).2,en i hi]
  have e:=hv i hi
  linear_combination -2*e

/-- For any specified physical moving chart and potential, both spatial
rows of (N4) follow from the actual lapse, shape, and normalized velocities.
The chart and potential are exactly those quantified in the Stage 10 target. -/
theorem physical_null_potential_curvature {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {Z w : V → ℝ} {k : ℝ → ℝ} {K : PartialHomeomorph V V}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) (ch : isMovingMiddlePoleChart L (fun i=>d i-d 1) F.base.coords Z K)
    (aw : AnalyticAt ℝ w (K F.base.coords)) (ak : AnalyticAt ℝ k (K F.base.coords 0))
    (meas : nullHeightReadings L (fun i=>d i-d 1) Z K w k (K F.base.coords)) :
    let U:=nullPencilVariation L (fun i=>d i-d 1) K 2 2;let C:=pd 2 (nullDevelopedSource w k)
    ∀ᶠ y in 𝓝 (K F.base.coords),∀ a : Fin 3,a≠0 → pd a C y+pd 2 w y*pd a (pd 2 w) y=pd a U y/2 := by
  intro U C
  have ord:=net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have reg := (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  let h:=(pd 2 w) ∘ K
  let E:=nullLapseEnergy L 0 2
  let R:=nullHeightBalance U C (pd 2 w) (-1)
  have u:=null_vertical_energy ch (sub_ne_zero.mpr hi.ne') (sub_ne_zero.mpr lo.ne)
  have c:=null_source_material_identity ch aw ak meas
  have eq : R ∘ K =ᶠ[𝓝 F.base.coords] nullHeightBalance E (pd 1 h) h 1 := by
    filter_upwards [u,c] with y v z
    change U (K y)=E y at v
    change C (K y)=pd 1 h y-(h y)^2 at z
    change U (K y)-2*C (K y)+(-1)*(h y*h y)=_
    rw [v,z];dsimp only [nullHeightBalance];ring
  have au : AnalyticAt ℝ U (K F.base.coords) := null_vertical_variation_analytic ch reg
  have ac : AnalyticAt ℝ C (K F.base.coords) := null_partial_analytic (null_developed_source_jet aw ak).1 2
  have av:=null_partial_analytic aw 2
  have zero:=physical_null_balance_stationary pos inj net reg ch aw ak meas
  have pulled : ∀ᶠ y in 𝓝 F.base.coords,pd 0 (R ∘ K) y=0 ∧ pd 2 (R ∘ K) y=0 := by
    filter_upwards [zero,null_partial_congr eq 0,null_partial_congr eq 2] with y s d₀ d₂
    exact ⟨d₀.trans (s 0 (by decide)),d₂.trans (s 2 (by decide))⟩
  have stat:=null_push_stationary ch (null_balance_jet au ac av (-1) 0).1 pulled
  filter_upwards [stat,au.eventually_analyticAt,ac.eventually_analyticAt,av.eventually_analyticAt] with y z a b v
  intro i hi
  have e:=z i hi
  rw [(null_balance_jet a b v (-1) i).2] at e
  linarith

/-- The two physical curvature rows integrate on the full parameter germ
to (N5), with an analytic time-only constant evaluated on the marked section. -/
theorem null_joint_curvature_primitive {w U : V → ℝ} {k : ℝ → ℝ} {q : V}
    (aw : AnalyticAt ℝ w q) (au : AnalyticAt ℝ U q) (ak : AnalyticAt ℝ k (q 0))
    (rows : ∀ᶠ y in 𝓝 q,∀ i : Fin 3,i≠0 → pd i (pd 2 (nullDevelopedSource w k)) y+
      pd 2 w y*pd i (pd 2 w) y=pd i U y/2) :
    ∃ Λ : ℝ → ℝ,AnalyticAt ℝ Λ (q 0) ∧ ∀ᶠ y in 𝓝 q,
      U y=2*pd 2 (nullDevelopedSource w k) y+(pd 2 w y)^2+Λ (y 0) := by
  let C:=pd 2 (nullDevelopedSource w k);let R:=nullHeightBalance U C (pd 2 w) (-1)
  have ac : AnalyticAt ℝ C q := null_partial_analytic (null_developed_source_jet aw ak).1 2
  have av:=null_partial_analytic aw 2
  have dx (i : Fin 3) (hi : i≠0) : pd i R =ᶠ[𝓝 q] 0 := by
    filter_upwards [rows,au.eventually_analyticAt,ac.eventually_analyticAt,av.eventually_analyticAt] with y row a b v
    change pd i (nullHeightBalance U C (pd 2 w) (-1)) y=0
    rw [(null_balance_jet a b v (-1) i).2]
    have e:=row i hi;change pd i C y+_= _ at e
    linarith
  obtain ⟨a,c⟩:=null_leaf_constant (null_balance_jet au ac av (-1) 0).1 (dx 1 (by decide)) (dx 2 (by decide))
  refine ⟨R ∘ nullTimeAnchor q,a,?_⟩
  filter_upwards [c] with y e
  change _=_+R (nullTimeAnchor q (y 0))
  change R y=R (nullTimeAnchor q (y 0)) at e
  rw [←e];dsimp only [R,C,nullHeightBalance];ring

end
end Ericksen.OneTwist
