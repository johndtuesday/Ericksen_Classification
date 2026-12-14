import Ericksen.PoleGaussBalance
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The developed curvature of the physical first pencil variation is
the determinant of the lowered shape throughout the chart germ. The
orientation and signature factors are computed in the same inverse coframe. -/
theorem pole_physical_cartesian_curvature {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) :
    let t:=fun k=>d k-d n
    let M:=poleVariationEntry L t i j K
    let B:=poleShapeEntry L t n i j K
    ∀ᶠ z in 𝓝 (K p),poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z=B 0 0 z*B 1 1 z-(B 0 1 z)^2 := by
  intro t M B
  have ns : t i≠0:=sub_ne_zero.mpr (inj.ne ni.symm)
  have nt : t j≠0:=sub_ne_zero.mpr (inj.ne nj.symm)
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using chart.2.2.2.1.continuousAt.tendsto
  filter_upwards [pole_developed_gauss_legs ij ni nj ns nt phys chart,
    lim.eventually (pole_shift_gauss_legs ij ni nj inj phys),pole_measured_inverse_rows chart] with z curv legs rows
  let y:=K.symm z
  have bal:=pole_signed_curvature_balance ns nt chart.2.2.2.2.2.1 chart.2.2.2.2.2.2.2.1 legs.1
  have det:=(pole_dyad_spectrum _ _ ns nt rows.2.2.1 rows.2.2.2.1 rows.2.2.2.2
    (netShapeRate L n i y) (netShapeRate L n j y) 0 0).2.2.2
  have shape : e*f*(B 0 0 z*B 1 1 z-(B 0 1 z)^2)=netShapeRate L n i y*netShapeRate L n j y := by
    simpa only [B,pole_shape_dyad] using det
  have unit : (e*f)^2=1:=by rw [mul_pow,chart.2.2.2.2.1,chart.2.2.2.2.2.1,one_mul]
  rw [show poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z=_ from curv,bal,legs.2,←shape]
  linear_combination (B 0 0 z*B 1 1 z-(B 0 1 z)^2)*unit

/-- Both shift derivatives of the lowered sectional numerator agree at
every slope sufficiently near the physical marked slope, for any pole. -/
theorem pole_physical_gauss_comparison {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) :
    poleGaussComparison L (fun k=>d k-d n) n i j K p := by
  apply (pole_gauss_comparison_iff ni nj inj phys chart).mpr
  let q:=K p
  have nr : q 1≠0:=chart.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds.1.ne'
  have s:=pole_slope_mark q nr
  have lim : Tendsto (poleSlopePoint q) (𝓝 (q 2/q 1)) (𝓝 q) := by simpa only [s.2] using (s.1 (q 2/q 1)).continuousAt.tendsto
  exact lim.eventually (pole_physical_cartesian_curvature ij ni nj inj phys chart)

/-- On an ordered fully coupled physical principal net a common rate-one
homothety cannot be tangent to any prescribed principal foliation on an
open neighborhood. Its value at the base point may vanish. -/
theorem physical_proper_tangency_exclusion {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) (n : Fin 3)
    (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) : False := by
  have excl {i j : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j) : False := by
    obtain ⟨p,e,f,g,h,T,K,tr,bad⟩:=(physical_proper_profile_obstruction pos inj lo hi net law coupled ij ni nj tangent).exists
    exact bad (pole_physical_gauss_comparison ij ni nj inj tr.1 tr.2.1)
  fin_cases n
  · exact excl (i:=1) (j:=2) (by decide) (by decide) (by decide)
  · exact excl (i:=0) (j:=2) (by decide) (by decide) (by decide)
  · exact excl (i:=0) (j:=1) (by decide) (by decide) (by decide)
end
end Ericksen.OneTwist
