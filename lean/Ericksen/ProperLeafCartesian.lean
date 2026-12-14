import Ericksen.ProperLeafStrain
namespace Ericksen.OneTwist
open Filter Topology
noncomputable section

/-- A unit-radius reading f continued by degree one in the leaf coordinates. -/
def properLeafVelocity (f : ℝ → ℝ) (h z : ℝ) := h*f (z/h)

/-- A unit-radius reading f continued by degree minus one in the leaf coordinates. -/
def properLeafShape (f : ℝ → ℝ) (h z : ℝ) := f (z/h)/h

/-- Actual Cartesian radial and vertical derivatives of degree-one velocity
and degree-minus-one shape entries, evaluated at the unit-radius section. -/
theorem proper_leaf_cartesian_jets {f : ℝ → ℝ} {x : ℝ} (reg : DifferentiableAt ℝ f x) :
    deriv (fun h=>properLeafVelocity f h x) 1=f x-x*deriv f x ∧
    deriv (properLeafVelocity f 1) x=deriv f x ∧
    deriv (fun h=>properLeafShape f h x) 1= -f x-x*deriv f x ∧
    deriv (properLeafShape f 1) x=deriv f x := by
  have d:=proper_degree_zero_jets (x:=1) one_ne_zero (z:=x) (f:=f) (by simpa using reg)
  have j:=d.1
  simp only [div_one,one_pow,mul_neg] at j
  have v:=(hasDerivAt_id (1:ℝ)).mul j
  have b:=j.div (hasDerivAt_id (1:ℝ)) one_ne_zero
  have vv : properLeafVelocity f 1=f := by funext t;simp [properLeafVelocity]
  have bb : properLeafShape f 1=f := by funext t;simp [properLeafShape]
  refine ⟨?_,by rw [vv],?_,by rw [bb]⟩
  · convert v.deriv using 1
    simp [properDegreeZero];ring
  · convert b.deriv using 1
    simp [properDegreeZero];ring

/-- Three Cartesian symmetric strain readings of the velocity, the two
Cartesian Codazzi readings of the shape, and the normalized volume balance
at (1,x). Each derivative acts on the indicated coordinate of its field. -/
def properCartesianStrainRows (ex ez k : ℝ) (V W A C F : ℝ → ℝ) (x : ℝ) : Prop :=
  let vx:=deriv (fun h=>properLeafVelocity V h x) 1
  let vz:=deriv (properLeafVelocity V 1) x
  let wx:=deriv (fun h=>properLeafVelocity W h x) 1
  let wz:=deriv (properLeafVelocity W 1) x
  ex*vx=A x ∧ ex*vz+ez*wx=2*C x ∧ ez*wz=F x ∧
    deriv (properLeafShape A 1) x=deriv (fun h=>properLeafShape C h x) 1 ∧
    deriv (properLeafShape C 1) x=deriv (fun h=>properLeafShape F h x) 1 ∧
    vx+wz+properLeafVelocity V 1 x=k

/-- The six Cartesian measurements agree with the slope equations wherever
the five measured profiles are differentiable. -/
theorem proper_leaf_cartesian_strain_iff {ex ez k x : ℝ} {V W A C F : ℝ → ℝ}
    (reg : ∀ f∈({V,W,A,C,F} : Set (ℝ → ℝ)),DifferentiableAt ℝ f x) :
    properCartesianStrainRows ex ez k V W A C F x ↔ properLeafStrainRows ex ez k V W A C F x := by
  have jV:=proper_leaf_cartesian_jets (reg V (by simp))
  have jW:=proper_leaf_cartesian_jets (reg W (by simp))
  have jA:=proper_leaf_cartesian_jets (reg A (by simp))
  have jC:=proper_leaf_cartesian_jets (reg C (by simp))
  have jF:=proper_leaf_cartesian_jets (reg F (by simp))
  simp only [properCartesianStrainRows,properLeafStrainRows,jV.1,jV.2.1,jW.1,jW.2.1,
    jA.2.2.2,jC.2.2.1,jC.2.2.2,jF.2.2.1]
  simp [properLeafVelocity]
end
end Ericksen.OneTwist
