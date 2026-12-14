import Ericksen.AngularInverseReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- If a physical inverse realizes a specified analytic Cartesian germ at a sphere mark,
that same analytic representative gives a physical section throughout a smaller cap. -/
theorem analytic_representative_section {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (o : 𝕊) (F : V → V) (an : AnalyticAt ℝ F o.val)
    (actual : sheet (mark:=(Subtype.val : 𝕊 → V)) F o∈realizedSphereInverses d D Y) :
    ∃ r>0,∃ P : 𝕊 → realizedSphereInverses d D Y,ContinuousOn P (ball o r) ∧
      ∀ x∈ball o r,inverseSphereProjection d D Y (P x)=x ∧
        (P x).val=sheet F x ∧ AnalyticAt ℝ F x.val := by
  classical
  let domain : Set 𝕊:={x | AnalyticAt ℝ F x.val}
  have op : IsOpen domain:=(isOpen_analyticAt ℝ F).preimage continuous_subtype_val
  have ct:=sheet_continuousOn (mark:=(Subtype.val : 𝕊 → V)) continuous_subtype_val F
  have near:=(ct.continuousAt (op.mem_nhds an)).eventually ((realized_sphere_inverses_open pos inj D Y).mem_nhds actual)
  obtain ⟨r,pr,inside⟩:=Metric.mem_nhds_iff.mp (near.and (op.mem_nhds an))
  let P (x : 𝕊) : realizedSphereInverses d D Y:=if hx : x∈ball o r then ⟨sheet F x,(inside hx).1⟩ else ⟨sheet F o,actual⟩
  have eq (x) (hx : x∈ball o r) : (P x).val=sheet F x:=by simp only [P,dif_pos hx]
  refine ⟨r,pr,P,?_,fun x hx=>⟨(congrArg AmbientGerm.base (eq x hx)).trans (sheet_base ..),eq x hx,(inside hx).2⟩⟩
  intro x hx
  apply IsInducing.subtypeVal.continuousWithinAt_iff.mpr
  exact ((ct.mono (fun _ h=>(inside h).2)).congr eq) x hx

/-- An extension of the reciprocal forward placement through a pole would extend the
original physical inverse on a single spatial cap, at every nearby lifted longitude. -/
theorem reciprocal_chart_cap_implies_section {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (c : MaterialCircleBand) (src : c.sourceCenter=0) (mat : c.material=Y) (spa : c.spatial=D)
    (U : Mat) (ort : U.transpose*U=1) {e : ℝ} (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,realizedSphereInverses d D Y)) (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    (cap : polarCapExtends (fun i=>(d i)⁻¹) c U 1 e (ambientInverseStrip S)) :
    angularCapSection (inverseSphereProjection d D Y) U ort e S := by
  obtain ⟨h,δ,pδ,mark,_,law,matchF⟩:=cap
  rw [mat,spa] at law
  rw [src] at mark
  let o:=angularSphereMap U ort (e,0)
  have m : h.chart.base.coords=o.val:=mark
  have seed:=reciprocal_physical_seed (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) h Y D law
  change (∃ f : BasedFrame (fun i : Fin 3=>((d i)⁻¹)⁻¹), _) at seed
  rw [show (fun i : Fin 3=>((d i)⁻¹)⁻¹)=d from funext fun i=>inv_inv _] at seed
  obtain ⟨f,_,_,pt,inv,_,push⟩:=seed
  let F:=placed h.chart
  have atO : f.point=o.val:=pt.trans m
  have analytic:=inverse_analytic_at_mark (isolated_both_rulers pos inj).1 pos inj f
  rw [inv,atO] at analytic
  have realized : sheet (mark:=(Subtype.val : 𝕊 → V)) F o∈realizedSphereInverses d D Y := by
    refine ⟨f,(by rw [sheet_base];exact atO),?_,push⟩
    exact ((sheet_graph F analytic _ univ).mpr ⟨mem_univ _,EventuallyEq.of_eq inv.symm⟩).2
  obtain ⟨r,pr,P,ct,right⟩:=analytic_representative_section pos inj D Y o F analytic realized
  refine ⟨min δ r,r,P,lt_min pδ pr,pr,ct,fun x hx=>(right x hx).1,?_⟩
  intro z hz
  let x:=angularSphereMap U ort z.val
  have near : x∈ball o r := by
    change dist (shellPoint 0 U 1 z.val.1 z.val.2) (shellPoint 0 U 1 e 0)<r
    exact (by simpa using shell_pole_distance 0 U ort zero_lt_one pole z.val.1 z.val.2 :
      dist _ _≤|z.val.1-e|).trans_lt (hz.trans_le (min_le_right ..))
  have base : (S z).val.base=x:=track z
  have val : (S z).val.value=↑F:=(matchF z (hz.trans_le (min_le_left ..))).2
  have atBase : AnalyticAt ℝ F (S z).val.base.val:=base.symm ▸ (right x near).2.2
  have eq:=sheet_eq (S z).val F atBase val
  rw [base] at eq
  exact ⟨near,Subtype.ext (eq.symm.trans (right x near).2.1.symm)⟩
end
end Ericksen.Plane.Dilation
