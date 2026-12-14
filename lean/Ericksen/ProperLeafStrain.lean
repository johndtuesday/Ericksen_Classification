import Ericksen.ProperLeafPencilInterval
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- The unit-radius equations for a degree-one velocity (xV,xW) and
a degree-minus-one shape with three symmetric entries (A,C,F).
The first three equations are twice-symmetric strain in the two signs,
the next two are Codazzi, and the last is the volume balance. -/
def properLeafStrainRows (ex ez k : ℝ) (V W A C F : ℝ → ℝ) (x : ℝ) : Prop :=
  ex*(V x-x*deriv V x)=A x ∧ ex*deriv V x+ez*(W x-x*deriv W x)=2*C x ∧
    ez*deriv W x=F x ∧ deriv A x= -C x-x*deriv C x ∧
    deriv C x= -F x-x*deriv F x ∧ V x-x*deriv V x+deriv W x+V x=k

/-- Differentiated xx and xz strain and the two Codazzi equations force
the mixed shape entry to be −xF. This eliminates the possible affine
offset without choosing a Hessian potential. -/
theorem proper_leaf_mixed_shape {ex ez k x : ℝ} {V W A C F : ℝ → ℝ}
    (reg : ∀ f∈({V,W,A,C,F} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x)
    (regV : DifferentiableAt ℝ (deriv V) x)
    (near : ∀ᶠ t in 𝓝 x,properLeafStrainRows ex ez k V W A C F t) :
    C x= -x*F x := by
  obtain ⟨_,_,wz,c1,c2,_⟩:=near.self_of_nhds
  have dx := (((reg V (by simp)).hasDerivAt.sub ((hasDerivAt_id x).mul regV.hasDerivAt)).const_mul ex)
  have xread : (fun t=>ex*(V t-t*deriv V t)) =ᶠ[𝓝 x] A := near.mono fun t h=>h.1
  have xjet := (dx.congr_of_eventuallyEq xread.symm).deriv
  have mix : (fun t=>ex*deriv V t+ez*W t-t*F t) =ᶠ[𝓝 x] (fun t=>2*C t) := by
    filter_upwards [near] with y h
    linear_combination h.2.1+y*h.2.2.1
  have left := ((regV.hasDerivAt.const_mul ex).add ((reg W (by simp)).hasDerivAt.const_mul ez)).sub
    ((hasDerivAt_id x).mul (reg F (by simp)).hasDerivAt)
  have mixed := (left.congr_of_eventuallyEq mix.symm).unique ((reg C (by simp)).hasDerivAt.const_mul 2)
  simp only [id_eq,one_mul] at xjet mixed
  linear_combination -xjet+c1+x*mixed-x*wz+x*c2

/-- Integrating Codazzi on the connected slope interval fixes α.
The same velocity fixes g = ε_z W and the scalar balance, with no
prescribed integration constants for the shape or the velocity. -/
theorem proper_leaf_shape_and_balance {a z ex ez k : ℝ} {V W A C F : ℝ → ℝ} (sz : ez^2=1)
    (reg : ∀ x∈Ioo a z,∀ f∈({V,W,A,C,F} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x)
    (regV : ∀ x∈Ioo a z,DifferentiableAt ℝ (deriv V) x)
    (rows : ∀ x∈Ioo a z,properLeafStrainRows ex ez k V W A C F x) :
    ∃ α : ℝ,∀ x∈Ioo a z,C x= -x*F x ∧ A x=α+x^2*F x ∧
      HasDerivAt (fun t=>ez*W t) (F x) x ∧
      (x^2+ex*ez)*F x-x*(ez*W x)=ex*k-2*α := by
  have mixed (x) (hx : x∈Ioo a z) : C x= -x*F x := by
    apply proper_leaf_mixed_shape (reg x hx) (regV x hx)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht;exact rows t ht
  have jet (x) (hx : x∈Ioo a z) : HasDerivAt (fun t=>A t+t*C t) 0 x := by
    convert (reg x hx A (by simp)).hasDerivAt.add ((hasDerivAt_id x).mul (reg x hx C (by simp)).hasDerivAt) using 1
    simp only [id_eq,one_mul]
    linear_combination -(rows x hx).2.2.2.1
  obtain ⟨α,const⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx=>(jet x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(jet x hx).deriv)
  refine ⟨α,?_⟩
  intro x hx
  obtain ⟨xx,xz,zz,_,_,vol⟩:=rows x hx
  have m:=mixed x hx
  have sh:=const x hx
  change A x+x*C x=α at sh
  have shape : A x=α+x^2*F x := by linear_combination sh-x*m
  refine ⟨m,shape,?_,?_⟩
  · rw [←zz];exact (reg x hx W (by simp)).hasDerivAt.const_mul ez
  · linear_combination ex*vol-2*xx-x*xz-2*x*m-2*shape-(ex*ez+x^2)*zz+ex*deriv W x*sz
end
end Ericksen.OneTwist
