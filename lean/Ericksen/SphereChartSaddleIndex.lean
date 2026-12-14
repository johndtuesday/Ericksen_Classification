import Ericksen.AnalyticSaddleIndex
import Ericksen.SphereHelicityAnalytics

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
local notation "D" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "C" => ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- Cartesian two-coordinate representation of the actual angular area flux. -/
def chartFluxField (J : ℝ×ℝ → ℝ×ℝ) (v : D) : D := (C).symm (J (C v))

/-- The Jacobian matrix here is the derivative of the measured angular flux.
Its trace equals the meridional and longitudinal diagonal readings. -/
theorem chart_flux_matrix_trace (J : ℝ×ℝ → ℝ×ℝ) (z : ℝ×ℝ) (dj : DifferentiableAt ℝ J z) :
    let p:=(C).symm z;let A:=fderiv ℝ (chartFluxField J) p;let L:=LinearMap.toMatrix' A.toLinearMap
    A=L.mulVecLin.toContinuousLinearMap ∧
      L.trace=fderiv ℝ (fun w=>(J w).1) z (1,0)+fderiv ℝ (fun w=>(J w).2) z (0,1) := by
  intro p A L
  have convertL : L.toLin'=A.toLinearMap:=Matrix.toLin'_toMatrix' _
  refine ⟨by ext w i;exact (congrFun (LinearMap.congr_fun convertL w) i).symm,?_⟩
  have mark : C p=z:=(C).apply_symm_apply _
  have jj:HasFDerivAt J (fderiv ℝ J z) (C p):=mark.symm ▸ dj.hasFDerivAt
  have da:HasFDerivAt (chartFluxField J) _ p:=
    (C).symm.hasFDerivAt.comp p (jj.comp p (C).hasFDerivAt)
  have ja:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z dj.hasFDerivAt).fderiv
  have jb:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z dj.hasFDerivAt).fderiv
  change L.trace= fderiv ℝ (Prod.fst ∘ J) z _+fderiv ℝ (Prod.snd ∘ J) z _
  change fderiv ℝ (Prod.fst ∘ J) z=_ at ja
  change fderiv ℝ (Prod.snd ∘ J) z=_ at jb
  rw [ja,jb]
  simp only [L,trace,Fin.sum_univ_two,LinearMap.toMatrix'_apply,A,da.fderiv]
  rfl

/-- At an outward zero in a regular angular chart, a nontrivial analytic
helicity germ forces negative determinant, an isolated zero and index minus
one for the actual area flux on every sufficiently small coordinate circle. -/
theorem director_regular_chart_index (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ) (chart : 0<Real.sin z.1)
    (ae : AnalyticAt ℝ e (regularShellMark 0 U z))
    (unit : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 (regularShellMark 0 U z)] fun _=>1)
    (bal : ∃ p,pressureBalances (Tilt.tensor e e) p (regularShellMark 0 U z))
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 (regularShellMark 0 U z)] fun y=>Y.rotation (e y))
    (zero : directorSphereField Y e (regularShellMark 0 U z)=0)
    (outward : 0<along e normRadius (regularShellMark 0 U z))
    (nonpos : let x:=regularShellMark 0 U z;dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0)
    (active : ¬ (∀ᶠ w in 𝓝 z,directorHelicity e (regularShellMark 0 U w)=0)) :
    let p:=(C).symm z;let X:=chartFluxField (angularQuotientFlux e 0 U ω)
    let L:=LinearMap.toMatrix' (fderiv ℝ X p).toLinearMap
    L.det<0 ∧ ∃ R : ℝ,0<R ∧ (∀ v : ℂ,‖v‖<R → (planarComplexField X p v=0 ↔ v=0)) ∧
      ∀ r : ℝ,0<r → r<R → hasCircleIndex (fun t=>planarComplexField X p (circleMap 0 r t)) (-1) := by
  intro p X L
  let S:=regularShellMark 0 U;let x:=S z;let J:=angularQuotientFlux e 0 U ω
  let H:=directorHelicity e ∘ S
  let b:=fun w : ℝ×ℝ=>Real.sin w.1*(dot (S w) (e (S w))-2*vectorDiv e (S w))
  have mark : C p=z:=(C).apply_symm_apply _
  obtain ⟨aj,ah,ab⟩:=director_angular_analytic_data e U ω z ae
  have analyticX : AnalyticAt ℝ X p:=(C).symm.analyticAt _ |>.comp
    ((mark.symm ▸ aj : AnalyticAt ℝ J (C p)).comp ((C).analyticAt p))
  have analyticH : AnalyticAt ℝ (H ∘ C) p:=(mark.symm ▸ ah : AnalyticAt ℝ H (C p)).comp ((C).analyticAt p)
  have analyticB : AnalyticAt ℝ (b ∘ C) p:=(mark.symm ▸ ab : AnalyticAt ℝ b (C p)).comp ((C).analyticAt p)
  have read:=director_shell_flux_read e Y U ω center ort det spin z
  have zJ : J z=0:=by simpa [zero,dot] using read
  have xz : X p=0:=by change (C).symm (J (C p))=_;rw [mark,zJ,map_zero]
  obtain ⟨lin,tr⟩:=chart_flux_matrix_trace J z aj.differentiableAt
  have ⟨one,rad⟩:=director_shell_radial_read e U ort z
  have pos : 0<normRadius x:=by rw [one];norm_num
  obtain ⟨neg,mult⟩:=director_sphere_zero_signs Y center ae.differentiableAt unit moves.self_of_nhds pos zero outward nonpos
  rw [director_sphere_divergence Y center ae.differentiableAt moves.self_of_nhds pos,one,one_mul] at neg
  rw [one,mul_one,rad] at mult
  have traceEq:=director_angular_divergence e Y U ω center ort det spin z ae.contDiffAt moves.self_of_nhds
  have negtrace : L.trace<0:=by rw [tr,traceEq];exact mul_neg_of_pos_of_neg chart neg
  have posWeight : 0<(b ∘ C) p:=by change 0<b (C p);rw [mark];exact mul_pos chart mult
  have live : ¬ (∀ᶠ v in 𝓝 p,(H ∘ C) v=0):=by
    intro flat;apply active;simpa [Function.comp_def] using ((C).symm.continuousAt (x:=z)).tendsto.eventually flat
  obtain ⟨pressure,hp⟩:=bal
  have shellT : Tendsto S (𝓝 z) (𝓝 x):=(regular_shell_mark_smooth 0 U).continuous.continuousAt
  have germ : ∀ᶠ w in 𝓝 z,fderiv ℝ H w (J w)=b w*H w:=by
    filter_upwards [shellT.eventually ae.eventually_analyticAt,shellT.eventually unit.eventuallyEq_nhds,
      shellT.eventually (eventually_eventually_nhds.mpr hp),shellT.eventually moves.eventuallyEq_nhds] with w aw uw pw mw
    exact director_angular_helicity e Y U ω center ort det spin w aw.contDiffAt uw ⟨pressure,pw⟩ mw
  have cT : Tendsto C (𝓝 p) (𝓝 z):=mark ▸ (C).continuousAt.tendsto
  apply analytic_helicity_local_index p L lin analyticX xz analyticH live analyticB.differentiableAt negtrace posWeight
  filter_upwards [cT.eventually germ,cT.eventually ah.eventually_analyticAt] with v hv av
  rw [fderiv_comp v av.differentiableAt (C).differentiableAt,(C).fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ H (C v) (C ((C).symm (J (C v))))=_
  rw [(C).apply_symm_apply];exact hv

end
end Ericksen.Plane.Dilation
