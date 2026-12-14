import Ericksen.MarkedAffinePressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Cartesian Phase Matrix Set Filter Topology

/-- At an adapted noncritical ray with nonzero mixed shear, the only
symmetric tangent variation with stationary radial row and stationary
three spectral invariants is zero. The inputs a,b,c are its tangent block. -/
theorem rank_tangent_block_zero (u v g h j a b c : ℝ) (nv : v≠0) (nh : h≠0)
    (traceJet : a+c=0)
    (minorJet : u*(a+c)+j*a+g*c-2*h*b=0)
    (detJet : u*(j*a+g*c-2*h*b)-v^2*c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have t : j*a+g*c-2*h*b=0:=by rw [traceJet,mul_zero,zero_add] at minorJet;linarith
  rw [t,mul_zero,zero_sub,neg_eq_zero] at detJet
  have zc: c=0:=(mul_eq_zero.mp detJet).resolve_left (pow_ne_zero _ nv)
  have za : a=0:=by linarith
  have zb : h*b=0:=by rw [za,zc] at t; linarith
  exact ⟨za,(mul_eq_zero.mp zb).resolve_left nh,zc⟩

/-- Along any entrywise differentiable symmetric matrix curve with locally
constant trace, adjugate trace and determinant, stationarity of the radial
row forces the whole derivative to vanish if the two adapted mixed entries
are nonzero. The adapted zero entry is required only at the evaluation point. -/
theorem rank_isospectral_curve_stationary (G : ℝ → Mat) (Z : Mat) (s : ℝ)
    (jets : ∀ i j,HasDerivAt (fun t=>G t i j) (Z i j) s)
    (laws : ∀ᶠ t in 𝓝 s,(G t).transpose=G t ∧ (G t).trace=(G s).trace ∧
      (G t).adjugate.trace=(G s).adjugate.trace ∧ (G t).det=(G s).det)
    (radial : ∀ i,Z 0 i=0) (adapted : G s 0 2=0)
    (nv : G s 0 1≠0) (nh : G s 1 2≠0) : Z=0 := by
  have symm (i j : Fin 3) : ∀ᶠ t in 𝓝 s,G t j i=G t i j :=
    laws.mono fun t h=>congrFun (congrFun h.1 i) j
  have sz (i j : Fin 3) : Z j i=Z i j :=
    (jets j i).unique ((jets i j).congr_of_eventuallyEq (symm i j))
  let a := fun t => G t 0 0
  let b := fun t => G t 0 1
  let c := fun t => G t 0 2
  let d := fun t => G t 1 1
  let e := fun t => G t 1 2
  let f := fun t => G t 2 2
  have traceLaw : (fun t => a t + d t + f t) =ᶠ[𝓝 s] fun _ => (G s).trace := by
    filter_upwards [laws] with t law
    rw [← law.2.1]
    simp [a,d,f,Matrix.trace,Fin.sum_univ_three]

  have minorLaw : (fun t => a t*d t + a t*f t + d t*f t - b t*b t - c t*c t - e t*e t)
      =ᶠ[𝓝 s] fun _ => (G s).adjugate.trace := by
    filter_upwards [laws,symm 0 1,symm 0 2,symm 1 2] with t law h10 h20 h21
    rw [← law.2.2.1]
    simp [a,b,c,d,e,f,Matrix.trace,Fin.sum_univ_three,adjugate_fin_three,h10,h20,h21]
    ring

  have detLaw : (fun t => a t*d t*f t + b t*c t*e t + b t*c t*e t
      - a t*e t*e t - d t*c t*c t - f t*b t*b t) =ᶠ[𝓝 s] fun _ => (G s).det := by
    filter_upwards [laws,symm 0 1,symm 0 2,symm 1 2] with t law h10 h20 h21
    rw [← law.2.2.2]
    simp [a,b,c,d,e,f,det_fin_three,h10,h20,h21]
    ring

  have traceJet := ((jets 0 0).add (jets 1 1) |>.add (jets 2 2)).unique
    ((hasDerivAt_const s _).congr_of_eventuallyEq traceLaw)
  have minorJet := ((jets 0 0).mul (jets 1 1)
    |>.add ((jets 0 0).mul (jets 2 2)) |>.add ((jets 1 1).mul (jets 2 2))
    |>.sub ((jets 0 1).mul (jets 0 1)) |>.sub ((jets 0 2).mul (jets 0 2))
    |>.sub ((jets 1 2).mul (jets 1 2))).unique
      ((hasDerivAt_const s _).congr_of_eventuallyEq minorLaw)
  have triple := ((jets 0 1).mul (jets 0 2)).mul (jets 1 2)
  have detJet := (((jets 0 0).mul (jets 1 1)).mul (jets 2 2)
    |>.add triple |>.add triple |>.sub (((jets 0 0).mul (jets 1 2)).mul (jets 1 2))
    |>.sub (((jets 1 1).mul (jets 0 2)).mul (jets 0 2))
    |>.sub (((jets 2 2).mul (jets 0 1)).mul (jets 0 1))).unique
      ((hasDerivAt_const s _).congr_of_eventuallyEq detLaw)
  simp only [radial,adapted,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at traceJet minorJet detJet
  obtain ⟨aa,ab,bb⟩:=rank_tangent_block_zero (G s 0 0) (G s 0 1) (G s 1 1) (G s 1 2)
    (G s 2 2) (Z 1 1) (Z 1 2) (Z 2 2) nv nh traceJet (by linear_combination minorJet) (by linear_combination detJet)
  ext i j
  fin_cases i <;> fin_cases j
  · exact radial 0
  · exact radial 1
  · exact radial 2
  · exact (sz 0 1).trans (radial 1)
  · exact aa
  · exact ab
  · exact (sz 0 2).trans (radial 2)
  · exact (sz 1 2).trans ab
  · exact bb

end
end Ericksen.Plane.Dilation
