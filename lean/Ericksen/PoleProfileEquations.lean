import Ericksen.PoleRayTensors
import Ericksen.PoleCartesianCodazzi
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The pointwise profile conditions on a measured slope. The last reading
is the scaled Cartesian first variation; equality to the shape determinant
is the remaining Gauss identity. -/
def poleMeasuredProfileRows (e f k σ δ : ℝ) (V W A C F P R U : ℝ → ℝ) (ξ curv : ℝ) : Prop :=
  (∀ H∈[V,W,A,C,F,P,R,U],AnalyticAt ℝ H ξ) ∧
  properLeafStrainRows e f k V W A C F ξ ∧
  e*P ξ+f*U ξ=σ ∧ e*f*(P ξ*U ξ-(R ξ)^2)=δ ∧
  (e*A ξ-f*F ξ)*R ξ=C ξ*(e*P ξ-f*U ξ) ∧ A ξ*F ξ-(C ξ)^2≠0 ∧
  properLeafCurvature P R U ξ=curv

/-- All six unit-radius slope equations follow from the actual signed
strain, volume, and Cartesian Codazzi readings at the reference radius. -/
theorem pole_slope_strain {V W A C F : Ericksen.Local.V → ℝ} {p : Ericksen.Local.V} {e f k ξ : ℝ}
    (nr : p 1≠0) (v : poleEulerAt V 1 (poleSlopePoint p ξ)) (w : poleEulerAt W 1 (poleSlopePoint p ξ))
    (a : poleEulerAt A (-1) (poleSlopePoint p ξ)) (c : poleEulerAt C (-1) (poleSlopePoint p ξ))
    (f' : poleEulerAt F (-1) (poleSlopePoint p ξ))
    (measured : let z:=poleSlopePoint p ξ
      e*pd 1 V z=z 1*A z ∧ e*pd 2 V z+f*pd 1 W z=2*z 1*C z ∧ f*pd 2 W z=z 1*F z)
    (vol : let z:=poleSlopePoint p ξ;pd 1 V z+pd 2 W z+V z/z 1=k)
    (cod : let z:=poleSlopePoint p ξ;pd 2 A z=pd 1 C z ∧ pd 2 C z=pd 1 F z) :
    let vel:=poleSlopeProfile p (p 1)⁻¹
    let shape:=poleSlopeProfile p (p 1)
    properLeafStrainRows e f k (vel V) (vel W) (shape A) (shape C) (shape F) ξ := by
  intro vel shape
  have vj:=(pole_velocity_slope_jet nr v).2
  have wj:=(pole_velocity_slope_jet nr w).2
  have aj:=(pole_shape_slope_jet a).2
  have cj:=(pole_shape_slope_jet c).2
  have fj:=(pole_shape_slope_jet f').2
  unfold properLeafStrainRows
  dsimp only [vel,shape]
  rw [←vj.1,←vj.2,←wj.1,←wj.2]
  refine ⟨measured.1,?_,measured.2.2,?_,?_,?_⟩
  · simpa only [poleSlopeProfile,mul_assoc] using measured.2.1
  · rw [←aj.2,cod.1,cj.1]
  · rw [←cj.2,cod.2,fj.1]
  · simpa only [poleSlopeProfile,div_eq_inv_mul] using vol

/-- The physical tensor profiles satisfy all the conditions of the
homogeneous leaf except identification of the measured Cartesian curvature
with the shape determinant. The section uses the original marked radius. -/
theorem pole_physical_profile_rows {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (transport : properDevelopedTransport d L X n i j p e f g h T K) :
    let t:=fun m=>d m-d n
    let q:=K p
    let D:=properMaterialVelocity n h K
    let B:=poleShapeEntry L t n i j K
    let M:=poleVariationEntry L t i j K
    let vel:=poleSlopeProfile q (q 1)⁻¹
    let sh:=poleSlopeProfile q (q 1)
    let pr:=poleSlopeProfile q 1
    ∃ k : ℝ,∀ᶠ ξ in 𝓝 (q 2/q 1),
      poleMeasuredProfileRows e f k (-(t i)⁻¹ + -(t j)⁻¹) ((-(t i)⁻¹)*(-(t j)⁻¹))
        (vel (D 1)) (vel (D 2)) (sh (B 0 0)) (sh (B 0 1)) (sh (B 1 1))
        (pr (M 0 0)) (pr (M 0 1)) (pr (M 1 1)) ξ
        ((q 1)^2*poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) (poleSlopePoint q ξ)) := by
  intro t q D B M vel sh pr
  obtain ⟨phys,chart,strain,⟨κ,_,vol⟩,_⟩:=transport
  have nr : q 1≠0:=chart.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds.1.ne'
  have s:=pole_slope_mark q nr
  have lim : Tendsto (poleSlopePoint q) (𝓝 (q 2/q 1)) (𝓝 q) := by simpa only [s.2] using (s.1 (q 2/q 1)).continuousAt.tendsto
  have un (m : Fin 3) (live : m≠0) : poleEulerAt (D m) 1 q := by
    have h:=centered_pole_velocity_euler phys chart live
    exact ⟨h.1,h.2.mono fun _ h=>by simpa only [one_mul] using h⟩
  have obs : ∀ᶠ z in 𝓝 q,∀ k m,poleEulerAt (B k m) (-1) z ∧ poleEulerAt (M k m) 0 z :=
    eventually_all.mpr fun k=>eventually_all.mpr fun m=>
      (pole_euler_near (pole_tensor_weights phys chart k m).1).and (pole_euler_near (pole_tensor_weights phys chart k m).2)
  have spec:=pole_physical_spectrum ni nj (sub_ne_zero.mpr (inj.ne ni.symm)) (sub_ne_zero.mpr (inj.ne nj.symm)) phys chart
  have cod:=pole_cartesian_codazzi ij ni nj inj phys chart
  refine ⟨κ (q 0),?_⟩
  filter_upwards [lim.eventually obs,lim.eventually strain,lim.eventually vol,lim.eventually cod,lim.eventually spec,
    lim.eventually (pole_euler_near (un 1 (by decide))),lim.eventually (pole_euler_near (un 2 (by decide)))] with ξ o rows balance closed S v w
  let z:=poleSlopePoint q ξ
  have av:= (pole_slope_jet (c:=(q 1)⁻¹) v.1).1
  have aw:= (pole_slope_jet (c:=(q 1)⁻¹) w.1).1
  have ash k m:= (pole_slope_jet (c:=q 1) (o k m).1.1).1
  have ap k m:= (pole_slope_jet (c:=1) (o k m).2.1).1
  refine ⟨?_,pole_slope_strain nr v w (o 0 0).1 (o 0 1).1 (o 1 1).1 rows balance closed,?_,?_,?_,?_,
    pole_curvature_rescaling nr (o 0 0).2 (o 0 1).2 (o 1 1).2⟩
  · intro H mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact av
    exact aw
    exact ash 0 0
    exact ash 0 1
    exact ash 1 1
    exact ap 0 0
    exact ap 0 1
    exact ap 1 1
  · simpa only [pr,poleSlopeProfile,one_mul] using S.1
  · simpa only [pr,poleSlopeProfile,one_mul] using S.2.1
  · simp only [sh,pr,poleSlopeProfile,one_mul]
    change (e*(q 1*B 0 0 z)-f*(q 1*B 1 1 z))*M 0 1 z=_
    have commute : (e*B 0 0 z-f*B 1 1 z)*M 0 1 z=B 0 1 z*(e*M 0 0 z-f*M 1 1 z):=S.2.2.1
    linear_combination q 1*commute
  · have live : B 0 0 z*B 1 1 z-(B 0 1 z)^2≠0:=S.2.2.2
    convert mul_ne_zero (pow_ne_zero 2 nr) live using 1
    dsimp [sh,poleSlopeProfile,z]
    ring
end
end Ericksen.OneTwist
