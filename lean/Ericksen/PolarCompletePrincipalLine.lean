import Ericksen.PolarInwardPrincipalArcs
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A single lifted principal line extends to every positive inward radius.
The arc has a genuine Cartesian derivative even at its initial mark, and
the height estimate holds simultaneously down the whole line. -/
theorem pole_complete_principal_line {d c q U w S e j R K C} (g : DevelopedPolarFamily d c q U w S)
    (tube : PolePrincipalTube g e j R K C) (pk : 0≤K) {b : ℝ} (pb : 0<b)
    (cap : b<R) (small : K*b*b≤1/4) (θ z : ℝ) (start : |z-Real.cos e|≤1/4) :
    ∃ f : ℝ → V,f b=![b,θ,z] ∧ PolePrincipalArc g j b z K (Ioc 0 b) f := by
  let I:=Ioc 0 b
  let arc (a : ℝ) : ℝ → V:=if ha : a∈I then
    (pole_inward_principal_arc g tube pk ha.1 ha.2 cap small θ z start).choose else fun _=>0
  have spec (a) (ha : a∈I) : arc a b=![b,θ,z] ∧ PolePrincipalArc g j b z K (Icc a b) (arc a) := by
    simpa only [arc,dif_pos ha] using (pole_inward_principal_arc g tube pk ha.1 ha.2 cap small θ z start).choose_spec
  have geom (a) (ha : a∈I) (t) (ht : t∈Icc a b) : arc a t 0=t ∧ |arc a t 2-Real.cos e|≤1/2 ∧
      HasDerivAt (arc a) (poleRadiusVelocity g j (arc a t)) t := by
    obtain ⟨rr,height,ode,_⟩:=(spec a ha).2 t ht
    have width:=(mul_le_mul_of_nonneg_left (sub_le_self b (ha.1.trans_le ht.1).le) (mul_nonneg pk pb.le)).trans small
    have ht' := abs_le.mp (height.trans width)
    exact ⟨rr,abs_le.mpr ⟨by linarith [ht'.1,(abs_le.mp start).1],by linarith [ht'.2,(abs_le.mp start).2]⟩,ode⟩
  have same (a a' t) (ha : a∈I) (ha' : a'∈I) (h₁ : a≤t) (h₂ : a'≤t) (ht : t≤b) : arc a t=arc a' t := by
    apply pole_inward_arc_unique (a:=t) g tube (ha.1.trans_le h₁) cap ((spec a ha).1.trans (spec a' ha').1.symm) _ ⟨le_rfl,ht⟩
    intro k hk s hs
    rcases (Set.mem_insert_iff.mp hk) with h|h
    · subst k;exact geom a ha s ⟨h₁.trans hs.1,hs.2⟩
    · rw [Set.mem_singleton_iff.mp h];exact geom a' ha' s ⟨h₂.trans hs.1,hs.2⟩
  let cut (s : ℝ):=if s≤b/2 then s/2 else b/4
  have adm (t) (ht : t∈I) : cut t∈I ∧ cut t<t := by
    have pt:=ht.1;have tb:=ht.2
    dsimp [cut,I];split <;> refine ⟨⟨by linarith,by linarith⟩,by linarith⟩
  let f (s : ℝ):=arc (cut s) s
  have ib : b∈I:=⟨pb,le_rfl⟩
  refine ⟨f,(spec _ (adm b ib).1).1,fun t ht=>?_⟩
  let a:=cut t
  obtain ⟨ha,at'⟩:=adm t ht
  obtain ⟨rr,height,ode,cart⟩:=(spec a ha).2 t ⟨at'.le,ht.2⟩
  have germ : f =ᶠ[𝓝 t] arc a := by
    rcases lt_or_eq_of_le ht.2 with tb|eq
    · filter_upwards [Ioo_mem_nhds at' tb] with s hs
      have is' : s∈I:=⟨ha.1.trans hs.1,hs.2.le⟩
      exact same (cut s) a s (adm s is').1 ha (adm s is').2.le hs.1.le hs.2.le
    · subst t
      have half : b/2<b:=by linarith
      filter_upwards [eventually_gt_nhds half] with s hs
      simp only [f,a,cut,if_neg (not_le.mpr hs),if_neg (not_le.mpr half)]
  exact ⟨rr,height,ode.congr_of_eventuallyEq germ,
    cart.congr_of_eventuallyEq (germ.mono fun s eq=>by simp only [eq])⟩

/-- From any sufficiently small starting radius on the smaller slab, the
same transverse label has complete inward arcs at every starting azimuth. -/
def PoleCompletePrincipalLines {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (j : Fin 3) : Prop :=
  ∃ R K C : ℝ,0<R ∧ 0≤K ∧ 0≤C ∧ PolePrincipalTube g e j R K C ∧
    ∀ b : ℝ,0<b → b<R → ∀ θ z : ℝ,|z-Real.cos e|≤1/4 →
      ∃ f : ℝ → V,f b=![b,θ,z] ∧ PolePrincipalArc g j b z K (Ioc 0 b) f

/-- The matched development, phase bounds, and isolated physical label
yield a single transverse label with complete inward principal lines. -/
theorem pole_physical_complete_lines {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) :
    ∃ j,j≠i ∧ PoleRadialLine g e j ∧ PoleCompletePrincipalLines g e j := by
  have rates:=pole_physical_quantitative_angles g pos inj H pole E iso
  obtain ⟨j,hj,_,_,_,_,line⟩:=pole_physical_radial_selection g pos inj H pole iso rates
  obtain ⟨R,K,C,pr,pk,pc,tube⟩:=pole_physical_principal_tube g pos inj H pole iso hj line
    (pole_quantitative_slab_divergence g pos inj H iso rates)
  let R':=min R (min 1 (1/(4*(K+1))))
  have p : 0 < R':=lt_min pr (lt_min zero_lt_one (by positivity))
  have rr : R'≤R:=min_le_left .. 
  refine ⟨j,hj,line,R',K,C,p,pk,pc,fun x px hx=>tube x px (hx.trans_le rr),?_⟩
  intro b pb cap θ z hz
  have one : b≤1 := cap.le.trans ((min_le_right ..).trans (min_le_left ..))
  have scale : b≤1/(4*(K+1)):=cap.le.trans ((min_le_right ..).trans (min_le_right ..))
  have prod:=(le_div_iff₀ (by positivity : 0<4*(K+1))).mp scale
  have small : K*b*b≤1/4:=by nlinarith [mul_le_mul_of_nonneg_left one (mul_nonneg pk pb.le)]
  exact pole_complete_principal_line g tube pk pb (cap.trans_le rr) small θ z hz
end
end Ericksen.Plane.Dilation
