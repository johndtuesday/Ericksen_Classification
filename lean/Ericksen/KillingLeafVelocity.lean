import Ericksen.KillingTangentProfile
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- Codazzi makes the vertical shape entry constant in x. The zz strain
equation then forces both this entry and the vertical velocity strain to vanish. -/
theorem tangent_vertical_strain_zero {a z t : ℝ} {H : ℝ → ℝ} (width : a<z)
    (codazzi : ∀ x∈Ioo a z,HasDerivAt H 0 x)
    (strain : ∀ x∈Ioo a z,x*H x=t) : t=0 ∧ ∀ x∈Ioo a z,H x=0 := by
  have zero (x : ℝ) (hx : x∈Ioo a z) : H x=0 := by
    have eq : (fun y=>y*H y) =ᶠ[𝓝 x] (fun _=>t) :=
      Filter.Eventually.mono (p:=fun y=>y∈Ioo a z) (isOpen_Ioo.mem_nhds hx) fun y hy=>strain y hy
    have d:=((hasDerivAt_id x).mul (codazzi x hx)).congr_of_eventuallyEq eq.symm
    simpa using d.deriv.symm
  obtain ⟨x,hx⟩:=nonempty_Ioo.mpr width
  exact ⟨by simpa [zero x hx] using (strain x hx).symm,zero⟩

/-- Integrating the radial velocity balance at fixed principal time gives
V = (k/2)x + D/x, and the xx strain gives the displayed shape coefficient. -/
theorem tangent_radial_velocity {a z k ex : ℝ} {V H : ℝ → ℝ}
    (positive : ∀ x∈Ioo a z,0<x)
    (bal : ∀ x∈Ioo a z,HasDerivAt V (k-V x/x) x)
    (strain : ∀ x∈Ioo a z,x*H x=ex*(k-V x/x)) :
    ∃ D : ℝ,∀ x∈Ioo a z,V x=k/2*x+D/x ∧ H x=ex*(k/2/x-D/x^3) := by
  have read (x : ℝ) (hx : x∈Ioo a z) : HasDerivAt (fun t=>t*V t) (k*x) x := by
    convert (hasDerivAt_id x).mul (bal x hx) using 1
    simp only [id_eq,one_mul]
    field_simp [(positive x hx).ne']
  have quad (x : ℝ) : HasDerivAt (fun t : ℝ=>k/2*t^2) (k*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (k/2) using 1
    simp
    ring
  obtain ⟨D,hD⟩:=isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun x hx=>(read x hx).differentiableAt.differentiableWithinAt)
    (fun x _=>(quad x).differentiableAt.differentiableWithinAt)
    (fun x hx=>(read x hx).deriv.trans (quad x).deriv.symm)
  refine ⟨D,?_⟩
  intro x hx
  have xc := (positive x hx).ne'
  have product : x*V x=k/2*x^2+D := hD hx
  have v : V x=k/2*x+D/x := by field_simp [xc];linear_combination 2*product
  refine ⟨v,?_⟩
  have shape:=strain x hx
  rw [v] at shape
  field_simp [xc] at shape ⊢
  linear_combination x*shape

/-- The fixed-time leaf equations give the F.3.10 contradiction before
integrating the radial velocity. The nonzero determinant supplies b ≠ 0. -/
theorem tangent_killing_leaf_impossible {a z t k b ex ez sigma delta : ℝ}
    {V H R U W : ℝ → ℝ} (width : a<z) (positive : ∀ x∈Ioo a z,0<x)
    (sx : ex^2=1) (sz : ez^2=1) (codazzi : ∀ x∈Ioo a z,HasDerivAt R 0 x)
    (vertical : ∀ x∈Ioo a z,x*R x=t) (det : ∀ x∈Ioo a z,H x*R x-b^2≠0)
    (balance : ∀ x∈Ioo a z,HasDerivAt V (k-ez*t-V x/x) x)
    (strain : ∀ x∈Ioo a z,x*H x=ex*(k-ez*t-V x/x))
    (reg : ∀ x∈Ioo a z,DifferentiableAt ℝ U x)
    (curvature : ∀ x∈Ioo a z,HasDerivAt (deriv U) (2*b^2) x)
    (spectral : ∀ x∈Ioo a z,(ez*U x-sigma/2)^2+ex*ez*(W x)^2=delta)
    (commute : ∀ x∈Ioo a z,H x*W x= -2*ex*b*(ez*U x-sigma/2)) : False := by
  obtain ⟨zt,zero⟩:=tangent_vertical_strain_zero width codazzi vertical
  subst t
  simp only [mul_zero,sub_zero] at balance strain
  obtain ⟨x,hx⟩:=nonempty_Ioo.mpr width
  have nz : b≠0 := by intro dead;simpa [zero x hx,dead] using det x hx
  obtain ⟨D,profile⟩:=tangent_radial_velocity positive balance strain
  apply tangent_killing_profile_impossible (A:=k/2) (D:=D) width positive nz sx sz reg curvature spectral
  intro w hw
  rw [← (profile w hw).2]
  exact commute w hw
end
end Ericksen.OneTwist
