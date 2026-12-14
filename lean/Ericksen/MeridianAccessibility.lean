import Ericksen.PhysicalMeridian

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- The rightmost point of the section circle centered a distance R to its left. -/
theorem PhysicalMeridian.on_circle {t q x} (m : PhysicalMeridian t q x) {R : ℝ} (pr : 0<R) (a z : ℝ) :
    m.atCoord a z∈meridianCenters m.basis R (m.atCoord (a-R) z) := by
  refine ⟨(R:ℂ),by simp [mem_sphere,Real.norm_of_nonneg pr.le],?_⟩
  rw [planeEmbed_components]; simp only [Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero]
  unfold PhysicalMeridian.atCoord; rw [sub_smul]; abel

/-- Cartesian marks of that circle have radial and axial displacements bounded
by its physical radius. -/
theorem PhysicalMeridian.circle_coordinates {t q x} (m : PhysicalMeridian t q x) {R a z : ℝ}
    {y : V} (hy : y∈meridianCenters m.basis R (m.atCoord (a-R) z)) :
    ∃ b h : ℝ, |b|≤R ∧ |h|≤R ∧ y=m.atCoord (a-R+b) (z+h) := by
  obtain ⟨p,mem,eq⟩ := hy
  rw [mem_sphere,dist_zero_right] at mem
  refine ⟨p.re,p.im,mem ▸ p.abs_re_le_norm,mem ▸ p.abs_im_le_norm,?_⟩
  rw [planeEmbed_components] at eq
  have e := eq_add_of_sub_eq eq.symm
  rw [e]; unfold PhysicalMeridian.atCoord; rw [add_smul,add_smul]; abel

/-- A single radial band contains every point of the meridian circle whenever
its rightmost radial coordinate lies between prescribed positive endpoints and
twice its radius fits in the lower margin. -/
theorem PhysicalMeridian.circle_in_band {t q x} (m : PhysicalMeridian t q x) {lo hi a z R : ℝ}
    (plo : 0<lo) (lower : lo+2*R≤a) (upper : a≤hi) {y : V}
    (hy : y∈meridianCenters m.basis R (m.atCoord (a-R) z)) :
    meridianRadial t q y=m.basis (basisVector 0) ∧ orbitRadiusSq t q y∈Icc (lo^2) (hi^2) := by
  obtain ⟨b,h,hb,_,rfl⟩ := m.circle_coordinates hy
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  have l : lo≤a-R+b := by linarith
  have u : a-R+b≤hi := by linarith
  obtain ⟨dir,sq⟩ := m.coordinate_readings (plo.trans_le l) (z+h)
  exact ⟨dir,sq ▸ ⟨pow_le_pow_left₀ plo.le l 2,pow_le_pow_left₀ (plo.le.trans l) u 2⟩⟩

/-- A sufficiently small initial circle and its actual marks lie inside the
single inverse continuation ball of the old chart. -/
theorem PhysicalMeridian.initial_distance {t q x} (m : PhysicalMeridian t q x) {R : ℝ}
    {y : V} (hy : y∈meridianCenters m.basis R (m.atCoord (m.radius-R) 0)) :
    dist y x≤R*(2*‖m.basis (basisVector 0)‖+‖m.basis (basisVector 1)‖) := by
  obtain ⟨b,h,hb,hh,eq⟩ := m.circle_coordinates hy
  let u := m.basis (basisVector 0)
  let v := m.basis (basisVector 1)
  have diff : y-x=(b-R) • u+h • v := by
    calc
      y-x=(m.origin+(m.radius-R+b) • u+(0+h) • v)-(m.origin+m.radius • u) :=
        congrArg₂ (fun l k : V => l-k) eq m.based
      _=_ := by rw [add_smul,sub_smul,sub_smul,zero_add]; abel
  have ab : |b-R|≤2*R := abs_le.mpr ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2,abs_nonneg b]⟩
  rw [dist_eq_norm,diff]
  have h1 := mul_le_mul_of_nonneg_right ab (norm_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right hh (norm_nonneg v)
  have h3 := norm_add_le ((b-R) • u) (h • v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at h3
  change _≤R*(2*‖u‖+‖v‖); nlinarith only [h1,h2,h3]

/-- The original infinitesimal intertwining germ in the source Cartesian chart. -/
def forwardMatch {d} (g : BasedFrame d) (s t : Generator 0) : Prop :=
  ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x)

/-- Every prescribed positive radius and finite axial displacement in the physical
meridian is accessible by actual compatible local charts from the original
off-axis mark. The original generators and both longitudinal force slopes persist. -/
theorem PhysicalMeridian.access {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {a : ℝ} (pa : 0<a) (z : ℝ) :
    ∃ h : BasedFrame d,h.point=m.atCoord a z ∧ forwardMatch h s t ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point := by
  obtain ⟨r,pr,boxes⟩ := uniform_inverse_frame_patch d iso pos inj ‖brackets g.state‖ (norm_nonneg _)
  obtain ⟨P⟩ := boxes g le_rfl
  let L := min m.radius a
  let B := max m.radius a
  have pL : 0<L := lt_min m.positive pa
  let D := 2*‖m.basis (basisVector 0)‖+‖m.basis (basisVector 1)‖
  have nd : 0≤D := by dsimp [D]; positivity
  obtain ⟨R,pR,bR⟩ := exists_between (lt_min (show 0<L/4 by positivity) (div_pos pr (show 0<D+1 by linarith)))
  have small : R*(D+1)<r := (lt_div_iff₀ (show 0<D+1 by linarith)).mp (bR.trans_le (min_le_right ..))
  have thin : R<L/4 := bR.trans_le (min_le_left ..)
  have margin : L/2+2*R≤L := by linarith only [thin]
  let c : CircleGeometry := ⟨s,t,q,spin,axis,L/2,B,half_pos pL,
    (half_le_self pL.le).trans ((min_le_left ..).trans (le_max_left ..)),R,pR,
    forceSlope (placed g.chart) s g.chart.base.coords,forceSlope (inverseCoord g.chart) t g.point⟩
  let A (v : ℝ) := (1-v)*m.radius+v*a
  let path (v : ℝ) := m.atCoord (A v-R) (v*z)
  have ct : ContinuousOn path (Icc 0 1) := by unfold path A PhysicalMeridian.atCoord; fun_prop
  have bands (v) (hv : v∈Icc (0:ℝ) 1) : admissibleMeridian c m.basis (path v) := by
    have lo : L≤A v := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left m.radius a) (sub_nonneg.mpr hv.2)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right m.radius a) hv.1
      dsimp [L,A]; nlinarith only [h1,h2]
    have hi : A v≤B := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left m.radius a) (sub_nonneg.mpr hv.2)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right m.radius a) hv.1
      dsimp [B,A]; nlinarith only [h1,h2]
    exact fun y hy => m.circle_in_band (R:=R) (z:=v*z) (half_pos pL) (margin.trans lo) hi hy
  have initialCenter : path 0=m.atCoord (m.radius-R) 0 := by simp [path,A]
  have finalCenter : path 1=m.atCoord (a-R) z := by simp [path,A]
  have gx : g.point=m.atCoord m.radius 0 := by simpa [PhysicalMeridian.atCoord] using m.based
  have actual : c.Realized g := ⟨(bands 0 ⟨le_rfl,zero_le_one⟩ g.point (by
    rw [initialCenter]; exact (congrArg (fun y => y∈meridianCenters m.basis c.radius (m.atCoord (m.radius-R) 0)) gx).mpr (m.on_circle pR _ _))).2,push,rfl,rfl⟩
  have init (y) (hy : y∈meridianCenters m.basis c.radius (path 0)) : realizedInverseAt d c P.inverse y := by
    have b := (bands 0 ⟨le_rfl,zero_le_one⟩ y hy).2
    rw [initialCenter] at hy
    have bound := m.initial_distance hy
    have within : y∈ball g.point r := by change dist y g.point<r; exact bound.trans_lt (by change R*D<r; nlinarith only [small,pR])
    obtain ⟨h,mark,_,_,inv,_,_,real⟩ := P.realized_at pr c actual within b
    exact ⟨h,mark,real,Filter.EventuallyEq.of_eq inv⟩
  obtain ⟨_,_,_,_,_,_,arrival⟩ := continue_meridian_path d iso pos inj c m.basis m.axial path ct bands P.inverse init
  have atEnd : m.atCoord a z∈meridianCenters m.basis c.radius (path 1) := finalCenter ▸ m.on_circle pR a z
  obtain ⟨h,mark,real,_⟩ := arrival _ atEnd
  exact ⟨h,mark,real.push,real.forward,real.inverse⟩

end
end Ericksen.Plane
