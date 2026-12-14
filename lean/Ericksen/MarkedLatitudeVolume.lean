import Ericksen.AngularMarkRebasing
import Ericksen.PhysicalAngularSection

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Meridian

/-- A single actual spherical section mark yields the oriented volume law on
a whole scalar germ for its specified readings. The longitude and the target
drift are free, and the source and target marks may have different latitudes. -/
theorem marked_latitude_volume {d : V} {N y : ℝ→ℝ} {k u : ℝ}
    (a : PhysicalAngularMark d N y k u) (hu : u∈Ioo (-1:ℝ) 1) :
    ∀ᶠ t in 𝓝 u,HasDerivAt y (k⁻¹/(Real.sqrt (N t))^3) t := by
  let f:=placed a.frame.chart
  let G:=cylindricalReading ∘ f ∘ meridianEmbedding
  have sec (s : ℝ) : angularSphere (angularSection s)=meridianEmbedding (unitMeridian s):=by
    ext i;fin_cases i <;> simp [angularSphere,angularSection,meridianEmbedding,unitMeridian,cyl]
  have tar : f (meridianEmbedding (unitMeridian u))=angularSphere a.target:=(sec u) ▸ a.targetPoint
  have weight : 0<1-(a.target 2)^2:=by
    nlinarith only [mul_pos (sub_pos.mpr a.regularLatitude.2) (show 0<1+a.target 2 by linarith only [a.regularLatitude.1])]
  have off : 0<(f (meridianEmbedding (unitMeridian u)) 0)^2+(f (meridianEmbedding (unitMeridian u)) 1)^2:=by
    rw [tar];simp only [sq];change 0<radiusSq (angularSphere a.target)
    rw [angularSphere,BlockStress.radius_cyl];exact sq_pos_of_pos (mul_pos a.regularRadius (Real.sqrt_pos.mpr weight))
  let m : RealizedMeridianMark d G k (unitMeridian u):=⟨a.frame,a.drift,a.mark.trans (sec u),off,a.rotation,a.dilation,Filter.EventuallyEq.rfl⟩
  have readings : (N =ᶠ[𝓝 u] meridianNormProfile G) ∧ (y =ᶠ[𝓝 u] meridianLatitude G):=by
    have rel : ∀ᶠ t in 𝓝 u,N t=meridianNormProfile G t ∧ y t=meridianLatitude G t:=by
      filter_upwards [a.readings] with t h
      let z:=f (meridianEmbedding (unitMeridian t))
      rw [sec t] at h
      have n : meridianNormProfile G t=dot z z:=by
        simp [meridianNormProfile,G,cylindricalReading,z,dot,Fin.sum_univ_three,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        ring
      have sq : 0≤dot z z:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
      change N t=normRadius z^2 ∧ y t=axialCosine z at h
      refine ⟨h.1.trans (by rw [n,normRadius,Real.sq_sqrt sq]),h.2.trans ?_⟩
      simp [meridianLatitude,n,G,cylindricalReading,axialCosine,normRadius,z]
    exact ⟨rel.mono fun _ h=>h.1,rel.mono fun _ h=>h.2⟩
  filter_upwards [(one_meridian_angular_equations hu m).2,readings.1,readings.2.eventually_nhds] with t der h g
  rw [h];simpa only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_comm] using der.congr_of_eventuallyEq g

end
end Ericksen.Variable
