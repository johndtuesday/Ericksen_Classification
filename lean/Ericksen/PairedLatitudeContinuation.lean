import Ericksen.MeridianRadiusClosure
import Ericksen.AnalyticLatitudeInverse
import Ericksen.PhysicalPoleAlternative

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

/-- The signed volume law constructs a single analytic latitude throughout the
marked positive interval, agreeing with the original latitude on a germ. -/
theorem signed_volume_primitive {N Y : ℝ→ℝ} {U : Set ℝ} {x κ : ℝ} (op : IsOpen U)
    (conn : IsPreconnected U) (hx : x∈U) (an : AnalyticOnNhd ℝ N U) (pos : ∀ t∈U,0<N t)
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt Y (κ/(Real.sqrt (N t))^3) t) :
    ∃ y : ℝ→ℝ,y =ᶠ[𝓝 x] Y ∧ AnalyticOnNhd ℝ y U ∧
      ∀ t∈U,HasDerivAt y (κ/(Real.sqrt (N t))^3) t := by
  have av : AnalyticOnNhd ℝ (fun t=>κ/(Real.sqrt (N t))^3) U:=fun t ht=>
    analyticAt_const.div ((meridian_sqrt_analytic (an t ht) (pos t ht)).pow 3)
      (pow_ne_zero _ (Real.sqrt_pos.mpr (pos t ht)).ne')
  obtain ⟨y,base,ay,dy⟩:=analytic_interval_primitive op conn hx av (Y x)
  have eq:=stationary_longitude_germ (f:=fun t=>y t-Y t) (by
    filter_upwards [op.mem_nhds hx,vol] with t ht actual
    have z : HasDerivAt (fun t=>y t-Y t) 0 t:=by simpa only [sub_self] using (dy t ht).sub actual
    apply z.hasFDerivAt.congr_fderiv;ext;simp)
  refine ⟨y,?_,ay,dy⟩
  filter_upwards [eq] with t h
  change y t-Y t=y x-Y x at h
  rw [base,sub_self] at h;exact sub_eq_zero.mp h

/-- A connected set of real latitudes containing an interior reading either
meets a scalar pole or stays within the unit interval throughout. -/
theorem latitude_pole_or_bound {S : Set ℝ} (conn : IsPreconnected S) {v : ℝ}
    (base : v∈S) (inside : v∈Ioo (-1:ℝ) 1) :
    (∃ e∈S,e^2=1) ∨ ∀ t∈S,|t|≤1 := by
  by_cases e : ∃ e∈S,e^2=1
  · exact Or.inl e
  right;intro t ht;rw [abs_le];constructor
  · by_contra! low
    exact e ⟨-1,conn.ordConnected.out ht base ⟨low.le,inside.1.le⟩,by norm_num⟩
  · by_contra! hi
    exact e ⟨1,conn.ordConnected.out base ht ⟨inside.2.le,hi.le⟩,by norm_num⟩

/-- For the forced forward Legendre germ, nonzero signed volume and reciprocal
norm give the archived continuation dichotomy. No reverse pressure equation
or regularity of the reverse norm is needed for this step. -/
theorem paired_scalar_continuation {N M y : ℝ→ℝ} {x κ A : ℝ} (hx : x∈Ioo (-1:ℝ) 1)
    (hy : y x∈Ioo (-1:ℝ) 1) (k : κ≠0) (pos : 0<N x) (sm : ContDiffAt ℝ 2 N x)
    (eq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A)
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(N t)⁻¹) :
    (∃ μ b : ℝ,N =ᶠ[𝓝 x] fun t=>μ+b*t^2) ∨
      ∃ (H : ℝ→ℝ) (U : Set ℝ) (e : ℝ),IsOpen U ∧ IsPreconnected U ∧ y x∈U ∧ e∈U ∧
        e^2=1 ∧ AnalyticOnNhd ℝ H U ∧ H =ᶠ[𝓝 (y x)] M := by
  obtain ⟨a,b,germ⟩:=local_legendre_representation hx sm eq
  let L:=legendreExtension A a b
  let I:=Ioo (-1:ℝ) 1
  let V:=I ∩ L ⁻¹' Ioi 0
  let U:=connectedComponentIn V x
  have an:=legendre_extension_analytic A a b
  have lx : 0<L x:=by change 0<legendreExtension A a b x; rw [←germ.self_of_nhds];exact pos
  have hxU : x∈U:=mem_connectedComponentIn (⟨hx,lx⟩ : x∈V)
  have op : IsOpen U:=(an.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).connectedComponentIn
  have conn : IsPreconnected U:=isPreconnected_connectedComponentIn
  have sub : U⊆V:=connectedComponentIn_subset _ _
  have al : AnalyticOnNhd ℝ L U:=fun t ht=>an t (sub ht).1
  have pl : ∀ t∈U,0<L t:=fun _ ht=>(sub ht).2
  obtain ⟨Y,yg,ay,dy⟩:=signed_volume_primitive op conn hxU al pl
    ((vol.and germ).mono fun t h=>(show N t=L t from h.2) ▸ h.1)
  have ic:=conn.image Y ay.continuousOn
  have base:=yg.self_of_nhds
  rcases latitude_pole_or_bound ic (mem_image_of_mem Y hxU) (base ▸ hy) with ⟨e,he,ep⟩|bd
  · obtain ⟨g,left,ov,ai,mapped⟩:=signed_latitude_inverse op conn k pl ay dy
    let H:=fun z=>(L (g z))⁻¹
    right;refine ⟨H,Y '' U,e,ov,ic,base ▸ mem_image_of_mem Y hxU,he,ep,?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      have ag:=ai (Y t) (mem_image_of_mem Y ht)
      exact ((left ht).symm ▸ al t ht : AnalyticAt ℝ L (g (Y t))).comp ag |>.inv
        (by change L (g (Y t))≠0;rw [left ht];exact (pl t ht).ne')
    · rw [←base,←mapped x hxU];change ∀ᶠ t in 𝓝 x,(L (g (Y t)))⁻¹=M (Y t)
      filter_upwards [op.mem_nhds hxU,yg,recip,germ] with t ht h p q
      change N t=L t at q;rw [left ht,h,←q];exact p.symm
  · have posI:=bounded_latitude_fills_arc isOpen_Ioo isPreconnected_Ioo hx lx an k dy
      (fun t ht=>bd _ (mem_image_of_mem Y ht))
    obtain ⟨T,ub⟩:=nonnegative_legendre_bounded A a b (fun t ht=>(posI t ht).le)
    have nc : (1:ℝ)∈closure I:=by rw [show I=Ioo (-1:ℝ) 1 from rfl,closure_Ioo (by norm_num : (-1:ℝ)≠1)];exact ⟨by norm_num,le_rfl⟩
    obtain ⟨_,poly⟩:=sparse_legendre_polynomial (Subset.rfl (s:=I)) nc ub
    exact Or.inl ⟨A/6-a,3*a,germ.mono fun t h=>h.trans (poly t)⟩

end
end Ericksen.Variable
