import Ericksen.DevelopedLiftJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix

/-- Euclidean unit direction in Cartesian coordinates, with value zero at zero. -/
def unitDirection (u : V) : V := (Real.sqrt (dot u u))⁻¹ • u

private theorem unit_square (u : V) (nu : u≠0) : dot (unitDirection u) (unitDirection u)=1 := by
  have pos : 0<dot u u:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => nu (dotProduct_self_eq_zero.mp h.symm))
  change dotProduct (_ • u) (_ • u)=_
  rw [smul_dotProduct,dotProduct_smul]
  change (Real.sqrt (dot u u))⁻¹*((Real.sqrt (dot u u))⁻¹*dot u u)=1
  field_simp [Real.sqrt_ne_zero'.mpr pos]

private theorem norm_of_square {u : V} (h : dot u u=1) : ‖u‖≤1 :=
  norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using h)

private theorem unit_bound (u : V) : ‖unitDirection u‖≤1 := by
  by_cases h : u=0
  · simp [h,unitDirection]
  exact norm_of_square (unit_square u h)

private theorem dot_limit {x y : ℕ → V} {u v : V} (cx : Tendsto x atTop (𝓝 u))
    (cy : Tendsto y atTop (𝓝 v)) : Tendsto (fun n => dot (x n) (y n)) atTop (𝓝 (dot u v)) :=
  tendsto_finset_sum _ (fun i _ => (tendsto_pi_nhds.mp cx i).mul (tendsto_pi_nhds.mp cy i))

/-- Every sequence of physical unit meridian tangents on a fixed angular
band has a subsequence with unit limit outside the span of the limiting
orbit velocity. Orthogonality is to the azimuthal component with pitch removed. -/
theorem AngularBand.meridian_velocity_subsequence {g p} (band : AngularBand g p)
    {Y : V} (cy : Tendsto (fun n => g.field (p n)) atTop (𝓝 Y)) (v : ℕ → V)
    (unit : ∀ᶠ n in atTop,dot (v n) (v n)=1)
    (meridian : ∀ᶠ n in atTop,dot (v n) (g.field (p n)-g.field band.center)=0) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ w : V,dot w w=1 ∧ (∀ a : ℝ,w≠a • Y) ∧
      Tendsto (v ∘ φ) atTop (𝓝 w) := by
  obtain ⟨w,_,φ,mono,cv⟩:=(isCompact_closedBall (0:V) 1).tendsto_subseq'
    (unit.mono (fun n h => by rw [mem_closedBall,dist_zero_right]; exact norm_of_square h)).frequently
  have sq : dot w w=1:=tendsto_nhds_unique (dot_limit cv cv) (tendsto_const_nhds.congr'
    ((mono.tendsto_atTop.eventually unit).mono fun _ h => h.symm))
  let z:=Y-g.field band.center
  have c:= (cy.sub_const (g.field band.center)).comp mono.tendsto_atTop
  have perp : dot w z=0:=tendsto_nhds_unique (dot_limit cv c) (tendsto_const_nhds.congr'
    ((mono.tendsto_atTop.eventually meridian).mono fun _ h => h.symm))
  have nz : z≠0:=by
    intro h
    have eq : Y=g.field band.center:=sub_eq_zero.mp h
    have low:=band.limit_square cy
    rw [eq,band.on_axis] at low
    have spin : dot g.spin g.spin≠0:=fun e => band.spin_ne (dotProduct_self_eq_zero.mp e)
    have pos:=sq_pos_of_ne_zero (mul_ne_zero spin band.positive.ne')
    rw [show dot (0:V) 0=0 by simp [dot]] at low
    exact (not_lt_of_ge low) pos
  have ax : dot (g.field band.center) z=0 := by
    have eq (n) : g.field (p n)-g.field band.center=g.rotation (p n-band.center):=by simp [Generator.field,map_sub]
    have orth (n) : dot (g.field band.center) (g.field (p n)-g.field band.center)=0:=by
      rw [eq]; have h:=g.skew (g.field band.center) (p n-band.center)
      simpa [band.on_axis,dot] using h
    exact tendsto_nhds_unique (dot_limit tendsto_const_nhds (cy.sub_const _)) (tendsto_const_nhds.congr fun n => (orth n).symm)
  refine ⟨φ,mono,w,sq,?_,cv⟩
  intro a ha
  have yz : dot Y z≠0:=by
    have eq : Y=z+g.field band.center:=by simp [z]
    change dotProduct Y z≠0; rw [eq,add_dotProduct,show dotProduct (g.field band.center) z=0 from ax,add_zero]
    exact fun h => nz (dotProduct_self_eq_zero.mp h)
  rw [ha] at perp
  change dotProduct (a • Y) z=0 at perp
  rw [smul_dotProduct,smul_eq_mul] at perp
  have zero:=(mul_eq_zero.mp perp).resolve_right yz
  simp [ha,zero,dot] at sq

/-- The radial and axial directions of the actual fixed-azimuth meridian. -/
def meridianRadial (g : Generator 0) (center x : V) : V := unitDirection (foot g.spin (x-center))

/-- The Cartesian lift of the coordinate circle centered in the meridian
so that its marked angle is at the specified physical point. -/
def markedMeridianCircle (g : Generator 0) (center x : V) (R θ : ℝ) : ℝ → V :=
  let u:=meridianRadial g center x
  let v:=unitDirection g.spin
  meridianCircle (x-(R*Real.cos θ) • u-(R*Real.sin θ) • v) u v R θ

/-- The unscaled physical circle passes through its specified mark. -/
theorem markedMeridianCircle_based (g : Generator 0) (center x : V) (R θ : ℝ) :
    markedMeridianCircle g center x R θ 0=x := by simp [markedMeridianCircle,meridianCircle]; abel

private theorem meridian_tangent {g : Generator 0} (center x : V) (spin : g.spin≠0)
    (off : foot g.spin (x-center)≠0) (θ : ℝ) :
    let u:=meridianRadial g center x
    let v:=unitDirection g.spin
    let w:=(-Real.sin θ) • u+Real.cos θ • v
    dot w w=1 ∧ dot w (g.field x-g.field center)=0 := by
  let f:=foot g.spin (x-center)
  let u:=unitDirection f
  let v:=unitDirection g.spin
  have eq : g.field x-g.field center=g.rotation (x-center):=by simp [Generator.field,map_sub]
  have axial : dotProduct g.spin (g.rotation (x-center))=0:=by
    rw [g.rotation_eq_cross]; simp [crossProduct,dotProduct,Fin.sum_univ_three]; ring
  have radial : dotProduct f (g.rotation (x-center))=0:=by
    change dotProduct ((x-center)-(height g.spin (x-center)) • g.spin) _=0
    rw [sub_dotProduct,smul_dotProduct,axial,smul_zero,sub_zero]
    have h:=g.skew (x-center) (x-center)
    rw [show dot (g.rotation (x-center)) (x-center)=dot (x-center) (g.rotation (x-center)) from dotProduct_comm _ _] at h
    change dot (x-center) (g.rotation (x-center))=0
    linarith only [h]
  have uv : dotProduct u v=0:=by
    change dotProduct ((Real.sqrt (dot f f))⁻¹ • f) ((Real.sqrt (dot g.spin g.spin))⁻¹ • g.spin)=0
    rw [smul_dotProduct,dotProduct_smul,dotProduct_comm f g.spin,show dotProduct g.spin f=0 from foot_normal _ _ spin]
    simp
  change dotProduct ((-Real.sin θ) • u+Real.cos θ • v) ((-Real.sin θ) • u+Real.cos θ • v)=1 ∧ dotProduct ((-Real.sin θ) • u+Real.cos θ • v) _=0
  constructor
  · simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      show dotProduct u u=1 from unit_square f off,show dotProduct v v=1 from unit_square _ spin,
      uv,show dotProduct v u=0 from (dotProduct_comm v u).trans uv]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [eq]; change dotProduct ((-Real.sin θ) • ((Real.sqrt (dot f f))⁻¹ • f)+Real.cos θ • ((Real.sqrt (dot g.spin g.spin))⁻¹ • g.spin)) _=0
    simp only [add_dotProduct,smul_dotProduct,axial,radial,smul_zero,add_zero]

/-- Fixed-radius actual circles in an angular or pitched target ruler have,
after the based zoom, a common subsequence with non-orbit-parallel limiting
unit velocity and vanishing acceleration. Angles, centers of circles and marks may vary. -/
theorem AngularBand.zoomed_meridian_subsequence {g p} (band : AngularBand g p)
    {Y : V} (cy : Tendsto (fun n => g.field (p n)) atTop (𝓝 Y)) (R : ℝ) (r : 0<R)
    (θ δ : ℕ → ℝ) (nd : ∀ n,δ n≠0) (small : Tendsto δ atTop (𝓝 0)) :
    let X:=fun n => curveZoom (markedMeridianCircle g band.center (p n) R (θ n)) (δ n)
    (∀ n,X n 0=0 ∧ ContDiff ℝ 2 (X n)) ∧
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ w : V,dot w w=1 ∧ (∀ a : ℝ,w≠a • Y) ∧
      Tendsto (fun n => deriv (X (φ n)) 0) atTop (𝓝 w) ∧
      Tendsto (fun n => deriv (deriv (X (φ n))) 0) atTop (𝓝 0) := by
  let u n:=meridianRadial g band.center (p n)
  let v:=unitDirection g.spin
  let o n:=p n-(R*Real.cos (θ n)) • u n-(R*Real.sin (θ n)) • v
  let X n:=curveZoom (meridianCircle (o n) (u n) v R (θ n)) (δ n)
  have jets n:=zoomed_circle_jets (o n) (u n) v R (θ n) (δ n) r (nd n)
  have vt : ∀ᶠ n in atTop,dot (deriv (X n) 0) (deriv (X n) 0)=1 ∧
      dot (deriv (X n) 0) (g.field (p n)-g.field band.center)=0 := by
    filter_upwards [band.radii] with n hn
    have off : foot g.spin (p n-band.center)≠0:=by
      intro eq
      have h:=hn.1
      simp [orbitRadiusSq,eq,dot] at h
      nlinarith [band.positive]
    rw [(jets n).2.2.1]; exact meridian_tangent _ _ band.spin_ne off _
  obtain ⟨φ,mono,w,unit,trans,cv⟩:=band.meridian_velocity_subsequence cy _ (vt.mono fun _ h => h.1) (vt.mono fun _ h => h.2)
  have acc:=zoomed_circle_acceleration o u (fun _ => v) θ δ R 2 r nd small
    (fun n => by rw [show (2:ℝ)=1+1 by norm_num]; exact add_le_add (unit_bound (foot g.spin (p n-band.center))) (unit_bound g.spin))
  exact ⟨fun n => ⟨(jets n).1,(jets n).2.1⟩,φ,mono,w,unit,trans,cv,acc.comp mono.tendsto_atTop⟩

end
end Ericksen.Plane
