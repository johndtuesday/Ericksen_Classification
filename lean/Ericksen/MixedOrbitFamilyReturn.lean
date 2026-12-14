import Ericksen.MixedOrbitCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- For cylindrical material orbits and planar current orbits the based
forward placement belongs to the listed Family 2. -/
theorem round_plane_listed {c : Chart} {g : Motion} {r k d a b : ℝ} {o A B : V}
    (proper : g.Q.det=1) (pr : 0<r) (live : k*b-d*a≠0) (ind : crossProduct A B≠0)
    (mark : roundOrbitMap g r k d a b 0=c.base.coords)
    (agree : ∀ᶠ q in 𝓝 (0:V),placed c (roundOrbitMap g r k d a b q)=planeOrbitMap o A B q) :
    ∃ (α β γ : ℝ) (nz : α*β≠0),listedFamily c (.cylinderPlane α β γ nz) := by
  obtain ⟨h,α,β,γ,nz,_,plane⟩:=mixed_orbit_planar_coordinates (o:=o) ind r k d a b live
  let f:=Family.cylinderPlane α β γ nz;let v₀:V:=![r,0,0]
  obtain ⟨zero,round⟩:=round_orbit_parameter_return (r:=r) live g
  have pull : Tendsto (cylinderRateCoordinates r k d a b) (𝓝 v₀) (𝓝 0):=zero ▸ (cylinder_rate_coordinates_jet r k d a b).1.continuous.continuousAt.tendsto
  have good : ∀ᶠ v in 𝓝 v₀,0<v 0:= (continuous_apply 0).continuousAt (lt_mem_nhds pr)
  obtain ⟨sm,det⟩:=regular_cylindrical_source proper v₀
  refine ⟨α,β,γ,nz,listed_of_parameter_germ c f g h v₀ ?_ sm (det.trans_ne pr.ne') good ?_⟩
  · change g.act (F3.source v₀)=_;rw [←round v₀ pr.le,zero];exact mark
  · filter_upwards [pull.eventually agree,good] with v eq pos
    change placed c (g.act (F3.source v))=_
    rw [←round v pos.le];exact eq.trans (plane v)

/-- For planar material orbits and cylindrical current orbits invert the
triangular planar coordinates at the physical mark. This produces listed
Family 1 on a full neighborhood with strictly positive radial square. -/
theorem plane_round_listed {c : Chart} {g : Motion} {r k d a b : ℝ} {o A B : V}
    (pr : 0<r) (live : k*b-d*a≠0) (ind : crossProduct A B≠0)
    (mark : planeOrbitMap o A B 0=c.base.coords)
    (agree : ∀ᶠ q in 𝓝 (0:V),placed c (planeOrbitMap o A B q)=roundOrbitMap g r k d a b q) :
    ∃ (α β γ e : ℝ) (nz : α*β≠0),listedFamily c (.planeCylinder α β γ e nz) := by
  obtain ⟨h,α,β,γ,nz,proper,plane⟩:=mixed_orbit_planar_coordinates (o:=o) ind r k d a b live
  have na:=left_ne_zero_of_mul nz;have nb:=right_ne_zero_of_mul nz
  have nu : α⁻¹*β⁻¹≠0:=mul_ne_zero (inv_ne_zero na) (inv_ne_zero nb)
  let f:=Family.planeCylinder α⁻¹ β⁻¹ (-(α*γ)) 0 nu
  let w:V:=![α*r^2/2,0,0]
  let v₀:V:=![r,0,0]
  let Vc (x:V) : V:=![Real.sqrt (2*α⁻¹*x 0),β⁻¹*x 1,α*β*x 2-α*γ*x 1]
  have g₀ : 2*α⁻¹*w 0=r^2:=by dsimp [w];field_simp [na];ring
  have pos : ∀ᶠ x in 𝓝 w,0<2*α⁻¹*x 0:=(continuous_const.mul (continuous_apply 0)).continuousAt (lt_mem_nhds (g₀.symm ▸ sq_pos_of_pos pr))
  have mk : Vc w=v₀:=by ext i;fin_cases i <;> simp [Vc,v₀,w,show 2*α⁻¹*(α*r^2/2)=r^2 from g₀,Real.sqrt_sq pr.le]
  have cont : Continuous Vc:=by apply continuous_pi;intro i;fin_cases i
                                · exact (continuous_const.mul (continuous_apply 0)).sqrt
                                · exact continuous_const.mul (continuous_apply 1)
                                · exact (continuous_const.mul (continuous_apply 2)).sub (continuous_const.mul (continuous_apply 1))
  obtain ⟨zero,round⟩:=round_orbit_parameter_return (r:=r) live g
  let L:=cylinderRateCoordinates r k d a b
  have pull : Tendsto (L ∘ Vc) (𝓝 w) (𝓝 0):=by
    have e : L (Vc w)=0:=mk ▸ zero
    exact e ▸ ((cylinder_rate_coordinates_jet r k d a b).1.continuous.comp cont).continuousAt.tendsto
  have back (x:V) (p:0<2*α⁻¹*x 0) : (Family.cylinderPlane α β γ nz).current (Vc x)=x:=by
    ext i;fin_cases i <;> dsimp [Family.current,Vc] <;> (try rw [Real.sq_sqrt p.le]) <;> field_simp [na,nb] <;> ring
  have base : h.act w=c.base.coords:=by
    have e:=plane (Vc w);rw [back w pos.self_of_nhds,mk,zero] at e;exact e.symm.trans mark
  have sm : ContDiff ℝ ∞ h.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear h.Q).contDiff.add (contDiff_const (c:=h.offset))
  refine ⟨_,_,_,_,nu,listed_of_parameter_germ c f h g w base (sm.of_le (by decide)).contDiffAt ?_ ?_ ?_⟩
  · change (jac h.act w).det≠0;rw [h.jac_act,proper];exact one_ne_zero
  · exact pos.mono fun x p=>by change 0<2*α⁻¹*x 0+0;simpa using p
  · filter_upwards [pull.eventually agree,pos] with x eq p
    change placed c (h.act x)=g.act (f.current x)
    conv_lhs => rw [←back x p,←plane]
    refine eq.trans ((round (Vc x) (Real.sqrt_nonneg _)).trans ?_)
    apply congrArg g.act
    change cyl _ _ _=cyl (Real.sqrt (2*α⁻¹*x 0+0)) (β⁻¹*x 1) (x 2/(α⁻¹*β⁻¹)+-(α*γ)*x 1)
    have ax : Vc x 2=x 2/(α⁻¹*β⁻¹)+-(α*γ)*x 1:=by dsimp [Vc];field_simp [na,nb];ring
    rw [add_zero,←ax];rfl
end
end Ericksen.Variable
