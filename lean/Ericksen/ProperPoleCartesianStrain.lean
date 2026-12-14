import Ericksen.ProperPoleStrain
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Material shape on two target tangents, pulled back using the actual
inverse derivative of the centered chart. -/
def properShapePair (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (K : PartialHomeomorph V V) (z u v : V) :=
  let y:=K.symm z
  let H:=fderiv ℝ (K.symm : V → V) z
  let entry k:=netShapeRate L n k y*((netLapse L k y)^2/t k)*(H u k)*(H v k)
  entry i+entry j

/-- Inverse differentials take a spatial vector to a true principal
leaf tangent, and its forward image is the starting spatial vector. -/
theorem centered_pole_inverse_tangents {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∀ᶠ z in 𝓝 (K p),K (K.symm z)=z ∧ ∀ w : V,w 0=0 →
      let v:=fderiv ℝ (K.symm : V → V) z w
      v n=0 ∧ fderiv ℝ (K : V → V) (K.symm z) v=w := by
  obtain ⟨_,src,fw,back,_,_,_,_,_,_,time,rows⟩:=chart
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  filter_upwards [K.open_target.mem_nhds (K.map_source src),back.eventually_analyticAt,
    lim.eventually (fw.eventually_analyticAt.and (rows.and (((continuous_apply n).continuousAt (x:=p)).tendsto.eventually time)))] with z inside inv data
  refine ⟨K.right_inv inside,?_⟩
  intro w hw v
  have same : (K : V → V) ∘ (K.symm : V → V) =ᶠ[𝓝 z] id := by
    filter_upwards [K.open_target.mem_nhds inside] with y hy
    exact K.right_inv hy
  have J:=DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) w
  rw [fderiv_comp z data.1.differentiableAt inv.differentiableAt,fderiv_id,ContinuousLinearMap.comp_apply] at J
  change fderiv ℝ (K : V → V) (K.symm z) v=w at J
  have first:=data.2.1.2.2.2.1 v
  rw [J,hw] at first
  exact ⟨(mul_eq_zero.mp first.symm).resolve_left data.2.2.1.ne',J⟩

/-- The physical strain quadratic form becomes the three Cartesian entries
of the first equation of (N7), with the actual inverse-chart shape. -/
theorem proper_cartesian_strain_entries {d t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (phys : properPhysicalPoleRows d L X n i j p) (chart : centeredPoleChart L t X n i j p e f g h T K) :
    let B:=fun a b : Fin 3=>fun z=>properShapePair L t n i j K z (basisVector a) (basisVector b)
    let U:=properMaterialVelocity n h K
    ∀ᶠ z in 𝓝 (K p),e*pd 1 (U 1) z=z 1*B 1 1 z ∧
      e*pd 2 (U 1) z+f*pd 1 (U 2) z=2*z 1*B 1 2 z ∧ f*pd 2 (U 2) z=z 1*B 2 2 z := by
  intro B U
  have back:=chart.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using back.continuousAt.tendsto
  filter_upwards [centered_pole_inverse_tangents chart,lim.eventually (centered_pole_strain phys chart)] with z inv strain
  have form (w : V) (hw : w 0=0) :
      e*w 1*fderiv ℝ (U 1) z w+f*w 2*fderiv ℝ (U 2) z w=z 1*properShapePair L t n i j K z w w := by
    let v:=fderiv ℝ (K.symm : V → V) z w
    obtain ⟨vt,J⟩:=inv.2 w hw
    have eq:=strain v vt
    dsimp only at eq
    rw [J,inv.1] at eq
    calc
      _ = _ := eq
      _ = _ := by dsimp [properShapePair,v]; ring
  have xx:=form (basisVector 1) (by simp [basisVector])
  have zz:=form (basisVector 2) (by simp [basisVector])
  have both:=form (basisVector 1+basisVector 2) (by simp [basisVector])
  have pol : properShapePair L t n i j K z (basisVector 1+basisVector 2) (basisVector 1+basisVector 2)=
      B 1 1 z+2*B 1 2 z+B 2 2 z := by simp only [properShapePair,B,map_add,Pi.add_apply];ring
  rw [pol] at both
  simp only [map_add,Pi.add_apply] at both
  change e*(basisVector 1 1)*pd 1 (U 1) z+f*(basisVector 1 2)*pd 1 (U 2) z=_ at xx
  change e*(basisVector 2 1)*pd 2 (U 1) z+f*(basisVector 2 2)*pd 2 (U 2) z=_ at zz
  simp [basisVector] at xx zz
  refine ⟨xx,?_,zz⟩
  change e*(basisVector 1 1+basisVector 2 1)*(pd 1 (U 1) z+pd 2 (U 1) z)+
    f*(basisVector 1 2+basisVector 2 2)*(pd 1 (U 2) z+pd 2 (U 2) z)=_ at both
  simp [basisVector] at both
  change e*pd 1 (U 1) z=z 1*B 1 1 z at xx
  change f*pd 2 (U 2) z=z 1*B 2 2 z at zz
  linear_combination both-xx-zz
end
end Ericksen.OneTwist
