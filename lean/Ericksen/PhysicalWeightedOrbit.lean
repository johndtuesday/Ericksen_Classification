import Ericksen.ComplexRotationPrelevel

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- Restrict a complex state polynomial to the weighted line through the
measured real state. The scale is a polynomial variable. -/
def stateOrbitPolynomial (S : Vec 17) : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i=>Polynomial.X^(weight i)*Polynomial.C (S i : ℂ))

def stateOrbitPoint (S : Vec 17) (t : ℂ) (i : Fin 17) : ℂ := t^(weight i)*(S i : ℂ)

theorem state_orbit_evaluation (S : Vec 17) (t : ℂ) (p : MvPolynomial (Fin 17) ℂ) :
    (stateOrbitPolynomial S p).eval t=eval (stateOrbitPoint S t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [stateOrbitPolynomial,Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Polynomial.eval_mul,hp]; congr 1
                    simp [stateOrbitPolynomial,stateOrbitPoint,mul_comm (S i : ℂ)]

/-- Equality on the strictly positive integer scales determines a complex
polynomial in the scaling parameter. -/
theorem polynomial_eq_on_positive_scales (p q : Polynomial ℂ)
    (law : ∀ n : ℕ,p.eval ((n:ℂ)+1)=q.eval ((n:ℂ)+1)) : p=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f:=fun n : ℕ=>(n:ℂ)+1) ?_).mono
  · rintro _ ⟨n,rfl⟩; exact law n
  · intro a b h; exact_mod_cast add_right_cancel h

/-- Every point of the entire complex weighted line through a genuine
frame state satisfies the paper's complex compatibility ideal. -/
theorem physical_orbit_compatible {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (t : ℂ) : stateOrbitPoint f.state t∈MvPolynomial.zeroLocus (paperIdeal d) := by
  obtain ⟨U,b,_,_,sys⟩:=f.system pos inj
  intro p hp
  have eq : stateOrbitPolynomial f.state p=0 := by
    apply polynomial_eq_on_positive_scales
    intro n
    have h:=sys.state_mem_scaled b ((n:ℝ)+1) (by positivity) p hp
    rw [state_orbit_evaluation,Polynomial.eval_zero]
    change eval (stateOrbitPoint f.state ((n:ℂ)+1)) p=0
    have coord : stateOrbitPoint f.state ((n:ℂ)+1)=fun i=>(dilation ((n:ℝ)+1) f.state i : ℂ) := by
      funext i; simp [stateOrbitPoint,dilation]
    rw [coord]; exact h
  rw [←state_orbit_evaluation,eq,Polynomial.eval_zero]

/-- The actual polynomial determining rows are covariant on the complex
weighted line through a realized state. Each row j gains precisely the
factor t to the power weight(j)+1. -/
theorem physical_orbit_row {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (t : ℂ) (i : Fin 3) (j : Fin 17) :
    eval₂ Complex.ofRealHom (stateOrbitPoint f.state t) (circuit d (geometricRhs d) i j)=
      t^(weight j+1)*(determining d i f.state j : ℂ) := by
  let p:=circuit d (geometricRhs d) i j
  let P:=stateOrbitPolynomial f.state (MvPolynomial.map Complex.ofRealHom p)
  let Q:Polynomial ℂ:=Polynomial.X^(weight j+1)*Polynomial.C (determining d i f.state j : ℂ)
  have ev (z : ℂ) : P.eval z=eval₂ Complex.ofRealHom (stateOrbitPoint f.state z) p := by
    rw [show P.eval z=_ from state_orbit_evaluation f.state z _,eval_map]
  have rhs (z : ℂ) : Q.eval z=z^(weight j+1)*(determining d i f.state j : ℂ) := by simp [Q]; exact mul_comm _ _
  have same : P=Q := by
    obtain ⟨U,b,_,_,sys⟩:=f.system pos inj
    apply polynomial_eq_on_positive_scales
    intro n
    rw [ev,rhs]
    have coord : stateOrbitPoint f.state ((n:ℂ)+1)=Complex.ofRealHom ∘ dilation ((n:ℝ)+1) f.state := by
      ext l; simp [stateOrbitPoint,dilation]
    rw [coord,←eval₂_comp]
    change (determining d i (dilation ((n:ℝ)+1) f.state) j : ℂ)=_
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
      congrArg Complex.ofReal (determining_scale sys b ((n:ℝ)+1) i j)
  exact ((ev t).symm.trans (congrArg (Polynomial.eval t) same)).trans (rhs t)

/-- Nonzero complex scale preserves rank and the entire kernel along the
physical weighted orbit. No algebraic covariance of unmeasured ambient
states is needed. -/
theorem physical_orbit_kernel {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (t : ℂ) (nz : t≠0) :
    let B:=complexKillingColumns d (fun i=>(f.state i : ℂ))
    let T:=complexKillingColumns d (stateOrbitPoint f.state t)
    LinearMap.ker T=LinearMap.ker B ∧ Module.finrank ℂ (LinearMap.range T)=Module.finrank ℂ (LinearMap.range B) := by
  let B:=complexKillingColumns d (fun i=>(f.state i : ℂ))
  let T:=complexKillingColumns d (stateOrbitPoint f.state t)
  have act (v : Fin 3 → ℂ) (j : Fin 17) : T v j=t^(weight j+1)*B v j := by
    have real (q : Poly 17) : eval₂ Complex.ofRealHom (fun i=>(f.state i : ℂ)) q=(eval f.state q : ℂ) :=
      (eval₂_comp Complex.ofRealHom f.state q).symm
    simp only [T,B,complexKillingColumns,LinearMap.coe_mk,AddHom.coe_mk,physical_orbit_row f pos inj,real,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; unfold determining; ring
  have ker : LinearMap.ker T=LinearMap.ker B := by
    ext v
    change T v=0 ↔ B v=0
    constructor
    · intro h; funext j; apply (mul_eq_zero.mp ((act v j).symm.trans (congrFun h j))).resolve_left (pow_ne_zero _ nz)
    · intro h; funext j; rw [act,h]; simp
  have a:=B.finrank_range_add_finrank_ker
  have b:=T.finrank_range_add_finrank_ker
  rw [ker] at b
  exact ⟨ker,Nat.add_right_cancel (b.trans a.symm)⟩

end
end Ericksen.Plane
