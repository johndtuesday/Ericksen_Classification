import Ericksen.LeafTimeReadings
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The three measured pullback identities in common leaf coordinates. -/
def leafReadings (a : Fin 3 → LeafForm) (f : V → V) (P Q : V → ℝ) (y : V) : Prop :=
  ∀ A,leafPull f (a 0) y A=A 0 ∧ leafPull f (a 1) y A=A 1+P y*A 0 ∧
    leafPull f (a 2) y A=A 2+Q y*A 0

/-- The coordinate form dxᶦ+S dt, defined without a metric. -/
def shiftedLeafRow (i : Fin 3) (S : V → ℝ) (y : V) : V →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i+S y • ContinuousLinearMap.proj 0

/-- The exterior derivative of a shifted row on constant directions. -/
theorem shifted_leaf_exterior (i : Fin 3) {S : V → ℝ} {y : V} (d : DifferentiableAt ℝ S y) (A B : V) :
    leafExterior (shiftedLeafRow i S) y A B=fderiv ℝ S y A*B 0-fderiv ℝ S y B*A 0 := by
  have der:=(d.hasFDerivAt.smul_const (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)).const_add (ContinuousLinearMap.proj i)
  unfold leafExterior;rw [show fderiv ℝ (shiftedLeafRow i S) y=_ from der.fderiv];rfl

/-- All four shift derivatives read directly from the cyclic coframe
equations. The cross entries retain both signs of the coefficients. -/
theorem leaf_shift_derivatives {a : Fin 3 → LeafForm} {f : V → V} {P Q k₁ k₂ : V → ℝ} {y : V}
    (sf : ContDiffAt ℝ 2 f y) (sa : ∀ i,DifferentiableAt ℝ (a i) (f y))
    (dP : DifferentiableAt ℝ P y) (dQ : DifferentiableAt ℝ Q y)
    (read : ∀ᶠ x in 𝓝 y,leafReadings a f P Q x) (cyc : leafCyclic a k₁ k₂ (f y)) :
    pd 1 P y=0 ∧ pd 2 Q y=0 ∧ pd 2 P y=k₁ (f y) ∧ pd 1 Q y= -k₂ (f y) := by
  let b:=fun i=>leafPull f (a i)
  have hp : b 1 =ᶠ[𝓝 y] shiftedLeafRow 1 P := read.mono fun _ h=>ContinuousLinearMap.ext fun v=>(h v).2.1
  have hq : b 2 =ᶠ[𝓝 y] shiftedLeafRow 2 Q := read.mono fun _ h=>ContinuousLinearMap.ext fun v=>(h v).2.2
  have c:=leaf_cyclic_pull sf sa cyc
  have eqP (i : Fin 3) := (c (basisVector i) (basisVector 0)).2.1
  have eqQ (i : Fin 3) := (c (basisVector i) (basisVector 0)).2.2
  have rp (A B : V) : leafExterior (b 1) y A B=leafExterior (shiftedLeafRow 1 P) y A B := by unfold leafExterior;rw [hp.fderiv_eq]
  have rq (A B : V) : leafExterior (b 2) y A B=leafExterior (shiftedLeafRow 2 Q) y A B := by unfold leafExterior;rw [hq.fderiv_eq]
  have p (i : Fin 3) (nz : i≠0) : pd i P y=k₁ (f y)*basisVector i 2 := by
    have e:=eqP i
    change leafExterior (b 1) y _ _=k₁ (f y)*(b 2 y _*b 0 y _-b 2 y _*b 0 y _) at e
    rw [rp,shifted_leaf_exterior _ dP,(read.self_of_nhds _).2.2,(read.self_of_nhds _).1,
      (read.self_of_nhds _).2.2,(read.self_of_nhds _).1] at e
    simpa [pd,basisVector,nz.symm] using e
  have q (i : Fin 3) (nz : i≠0) : pd i Q y= -(k₂ (f y)*basisVector i 1) := by
    have e:=eqQ i
    change leafExterior (b 2) y _ _=k₂ (f y)*(b 0 y _*b 1 y _-b 0 y _*b 1 y _) at e
    rw [rq,shifted_leaf_exterior _ dQ,(read.self_of_nhds _).1,(read.self_of_nhds _).2.1,
      (read.self_of_nhds _).1,(read.self_of_nhds _).2.1] at e
    simpa [pd,basisVector,nz.symm] using e
  exact ⟨by simpa [basisVector] using p 1 (by decide),by simpa [basisVector] using q 2 (by decide),
    by simpa [basisVector] using p 2 (by decide),by simpa [basisVector] using q 1 (by decide)⟩

/-- A covector and a coordinate differential agreeing on the entire leaf
tangent plane differ by their measured time coefficient times dt. -/
theorem leaf_covector_split {b h : V →L[ℝ] ℝ} (tan : ∀ v : V,v 0=0 → h v=b v) (A : V) :
    b A=h A+(b (basisVector 0)-h (basisVector 0))*A 0 := by
  let v:=A-A 0 • basisVector 0
  have zero : v 0=0 := by simp [v,basisVector]
  have e:=tan v zero
  simp only [v,map_sub,map_smul,smul_eq_mul] at e
  linear_combination -e
end
end Ericksen.OneTwist
