import Ericksen.ProperSpiralProfile

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- The squared-speed quotient of the actual unit-rate fields at the restored
Cartesian positions of the based finite developments. -/
def properDiskQuotient {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (z : P) :=
  let S:=sourceOrbitSlice Q m n
  let T:=targetOrbitSlice Q m n
  properSpeedSq D (T.origin+T.scale • T.position z)/properSpeedSq Y (S.origin+S.scale • S.position z)

/-- At each finite index the developed quotient agrees on the marked germ
with the physical quotient composed with the original inverse placement. -/
theorem proper_disk_germ {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (nz : brackets (g (Q.index n)).state≠0) :
    ∀ᶠ z in 𝓝 m.label,let T:=targetOrbitSlice Q m n
    let x:=T.origin+T.scale • T.position z
    properDiskQuotient Q m Y D n z=properSpeedSq D x/properSpeedSq Y (inverseCoord (g (Q.index n)).chart x) := by
  filter_upwards [(finite_slice_germ Q m n nz).2.2] with z hz
  unfold properDiskQuotient; dsimp only; rw [hz]

/-- One fixed closed label disk carries pointwise convergence of the actual
centered speed quotients to their explicit transverse spiral profile.
The hypotheses track the physical velocities along the tangent's own indices. -/
theorem proper_disk_first_variation {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1)
    (nz : ∀ n,brackets (g (Q.index n)).state≠0)
    (high : Tendsto (fun n=>‖brackets (g (Q.index n)).state‖) atTop atTop)
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v)) :
    ∃ r : ℝ,0<r ∧ ∀ z∈closedBall m.label r,
      Tendsto (fun n=>(properDiskQuotient Q m.toMarkedCylinder Y D n z-
        properDiskQuotient Q m.toMarkedCylinder Y D n m.label)/(g (Q.index n)).scale)
        atTop (𝓝 (properSpiralProfile m Y D z)) := by
  obtain ⟨r,pr,_,src,dst⟩:=finite_slice_limits Q a m.toMarkedCylinder
  refine ⟨r,pr,?_⟩;intro z hz
  let S:=sourceOrbitSlice Q m.toMarkedCylinder
  let T:=targetOrbitSlice Q m.toMarkedCylinder
  have base (n) := finite_slice_germ Q m.toMarkedCylinder n (nz n)
  have pos (n) : 0<(g (Q.index n)).scale:=inv_pos.mpr (norm_pos_iff.mpr (nz n))
  have small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  have lim:=proper_speed_quotient_limit Y D (fun n=>(S n).origin) (fun n=>(T n).origin)
    (fun n=>(S n).position z) (fun n=>(T n).position z) (fun n=>(g (Q.index n)).scale)
    Q.u Q.v _ _ (Eventually.of_forall fun n=>(pos n).ne') small Q.material_nonzero cu cv
    (src.tendsto_at hz) (dst.tendsto_at hz)
  apply (tendsto_congr' (Eventually.of_forall fun n=>?_)).mpr lim
  simp only [properDiskQuotient,(base n).1,(base n).2.1,smul_zero,add_zero]
  rfl

/-- Two squared-error bounds and a nonzero quotient difference limit
give an eventual upper bound for the positive zoom scale by the square
of the phase amplitude. The common reference can vary with the index. -/
theorem scale_bound_of_speed_gap (A B ref η δ : ℕ → ℝ) (v K : ℝ)
    (pos : ∀ᶠ n in atTop,0<δ n) (nv : v≠0)
    (gap : Tendsto (fun n=>(A n-B n)/δ n) atTop (𝓝 v))
    (bound : ∀ᶠ n in atTop,|A n-ref n|≤K*(η n)^2 ∧ |B n-ref n|≤K*(η n)^2) :
    ∀ᶠ n in atTop,δ n≤(4*K/|v|)*(η n)^2 := by
  have pv:=abs_pos.mpr nv
  filter_upwards [pos,bound,gap.abs.eventually (lt_mem_nhds (half_lt_self pv))] with n pd b g
  change |v|/2 < |(A n-B n)/δ n| at g
  rw [abs_div,abs_of_pos pd,lt_div_iff₀ pd] at g
  have h:=abs_sub_le (A n) (ref n) (B n)
  rw [abs_sub_comm (ref n)] at h
  rw [div_mul_eq_mul_div,(le_div_iff₀ pv)]
  nlinarith only [g,h,b.1,b.2]

/-- In any prescribed neighborhood of the spiral label there is a single
test point with nonzero first variation. If the Schur squared-error bounds
hold at it and at the base, the rate ε = O(η²) follows on that subsequence. -/
theorem proper_disk_scale_bound {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1)
    (spin : Y.rotation Q.u≠0) (nz : ∀ n,brackets (g (Q.index n)).state≠0)
    (high : Tendsto (fun n=>‖brackets (g (Q.index n)).state‖) atTop atTop)
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (U : Set P) (around : U∈𝓝 m.label) :
    let β:=properDiskQuotient Q m.toMarkedCylinder Y D
    ∃ z∈U,properSpiralProfile m Y D z≠0 ∧ ∀ (η ref : ℕ → ℝ) (K : ℝ),
      (∀ᶠ n in atTop,|β n z-ref n|≤K*(η n)^2 ∧ |β n m.label-ref n|≤K*(η n)^2) →
      ∀ᶠ n in atTop,(g (Q.index n)).scale≤(4*K/|properSpiralProfile m Y D z|)*(η n)^2 := by
  dsimp only
  obtain ⟨r,pr,lim⟩:=proper_disk_first_variation Q a m Y D nz high cu cv
  have ex : ∃ z∈U∩closedBall m.label r,properSpiralProfile m Y D z≠0:=by
    by_contra! all
    apply proper_profile_nonconstant m Y D spin Q.spatial_nonzero m.label 0
    filter_upwards [around,closedBall_mem_nhds m.label pr] with z hz hb
    exact all z ⟨hz,hb⟩
  obtain ⟨z,⟨mem,disk⟩,gap⟩:=ex
  exact ⟨z,mem,gap,fun η ref K b=>scale_bound_of_speed_gap _ _ ref η _ _ K
    (Eventually.of_forall fun n=>inv_pos.mpr (norm_pos_iff.mpr (nz n))) gap (lim z disk) b⟩

end
end Ericksen.Plane.Dilation
