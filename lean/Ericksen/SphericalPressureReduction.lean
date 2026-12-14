import Ericksen.PureDilationRadialTwist

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Matrix

/-- Squared length of the radius differential in a spherical orthonormal frame. -/
def gradientSquare (G : Mat) := ∑ a : Fin 2,(angularCovector G a)^2

/-- The tensor whose divergence occurs in the pressure cancellation is N times H. -/
def weightedShape (G : Mat) (a b : Fin 2) := G 0 0*angularShape G a b

/-- A scalar primitive for the exact part of the inverse angular force. -/
def inverseGauge (L : ℝ) (G : Mat) :=
  (G 0 0)^2*(angularShape G).trace-3*L*G 0 0/2+3*(G 0 0)^2/4

/-- In dimension two the inverse shape and the trace of the three-dimensional
strain give the exact cofactor and trace formulas in any spherical frame. -/
theorem shape_inverse_trace (G : Mat) (sym : G.transpose=G) (vol : G.det=1) (nz : G 0 0≠0) :
    let u:=G 0 0
    let H:=angularShape G
    H⁻¹=u^3 • (H.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)-H) ∧
    H.trace=G.trace/u-1-gradientSquare G/(4*u^2) := by
  intro u H
  have h:=spherical_shape_blocks G sym vol nz
  constructor
  · rw [Matrix.inv_def,h.1];simp only [one_div, Ring.inverse_eq_inv',inv_inv]
    congr 1;ext i j;fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two,Matrix.trace,Fin.sum_univ_two] <;> ring
  · have one:=h.2.1 (0:Fin 2) 0
    have two:=h.2.1 (1:Fin 2) 1
    change G 1 1=u*H 0 0+_ at one
    change G 2 2=u*H 1 1+_ at two
    simp only [Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.diag_apply,gradientSquare,one,two]
    dsimp only [u,H] at *;field_simp [nz];ring

private theorem block_as_difference (G : Mat) (sym : G.transpose=G) (vol : G.det=1)
    (nz : G 0 0≠0) (i j : Fin 2) :
    inverseBlock G i j=(if i=j then (G 0 0)^2*(angularShape G).trace else 0)-G 0 0*weightedShape G i j := by
  unfold inverseBlock;rw [(shape_inverse_trace G sym vol nz).1]
  by_cases eq : i=j <;> simp [eq,Matrix.one_apply,weightedShape] <;> field_simp [nz] <;> ring

/-- The two pressure reductions before taking exterior derivatives. The input is
two differentiable Gram curves in parallel angular frames, with the radius jet,
symmetric Hessian, its Poisson trace and the pointwise volume and trace data.
All block derivatives are taken on those same curves. -/
theorem normal_frame_pressure_reduction (g : Fin 2 → ℝ → Mat) (G : Mat) (P₀ L : ℝ)
    (base : ∀ j,g j 0=G) (smooth : ∀ j i k,DifferentiableAt ℝ (fun t=>g j t i k) 0)
    (metric : ∀ j,∀ᶠ t in 𝓝 0,(g j t).transpose=g j t ∧ (g j t).det=1 ∧ (g j t).trace=L)
    (nz : G 0 0≠0)
    (du : ∀ j,HasDerivAt (fun t=>g j t 0 0) (angularCovector G j) 0)
    (symHess : ∀ i j,deriv (fun t=>angularCovector (g i t) j) 0=deriv (fun t=>angularCovector (g j t) i) 0)
    (poisson : (∑ j : Fin 2,deriv (fun t=>angularCovector (g j t) j) 0)=P₀-6*G 0 0) (a : Fin 2) :
    let u:=G 0 0
    let w:=angularCovector G
    let H:=angularShape G
    let s:=gradientSquare G
    let X:=∑ j : Fin 2,deriv (fun t=>weightedShape (g j t) a j) 0
    let sₐ:=deriv (fun t=>gradientSquare (g a t)) 0
    (∑ j : Fin 2,deriv (fun t=>forwardBlock (g j t) a j) 0)+3/2*w a =
        X+(P₀/(4*u)-s/(4*u^2))*w a+sₐ/(8*u) ∧
    (∑ j : Fin 2,deriv (fun t=>inverseBlock (g j t) a j) 0)-3/(2*u^2)*(H⁻¹.mulVec w a) =
        -u*X+(u/2)*(H.mulVec w a)+3*s/(8*u)*w a+deriv (fun t=>inverseGauge L (g a t)) 0 := by
  intro u w H s X sa
  let b:=fun j i=>deriv (fun t=>angularCovector (g j t) i) 0
  have ww (j i : Fin 2) : HasDerivAt (fun t=>angularCovector (g j t) i) (b j i) 0 :=
    ((differentiableAt_const (2:ℝ)).mul (smooth j i.succ 0)).hasDerivAt
  have nn (j) : g j 0 0 0≠0:=base j ▸ nz
  have wd (j i k : Fin 2) : DifferentiableAt ℝ (fun t=>weightedShape (g j t) i k) 0 :=
    (smooth j 0 0).mul (((smooth j i.succ k.succ).sub (((smooth j i.succ 0).mul (smooth j k.succ 0)).div (smooth j 0 0) (nn j))).div (smooth j 0 0) (nn j))
  let D:=fun j=>deriv (fun t=>weightedShape (g j t) a j) 0
  have ga (j : Fin 2) : DifferentiableAt ℝ (fun t=>(g j t 0 0)^2*(angularShape (g j t)).trace) 0 := by
    apply (smooth j 0 0 |>.pow 2).mul
    apply DifferentiableAt.sum;intro i _
    exact ((smooth j i.succ i.succ).sub (((smooth j i.succ 0).mul (smooth j i.succ 0)).div (smooth j 0 0) (nn j))).div (smooth j 0 0) (nn j)
  let dg:=fun j=>deriv (fun t=>(g j t 0 0)^2*(angularShape (g j t)).trace) 0
  have fwd (j : Fin 2) : deriv (fun t=>forwardBlock (g j t) a j) 0=
      D j+(b j a*w j+w a*b j j)/(4*u)-w a*w j*w j/(4*u^2) := by
    have h:=((wd j a j).hasDerivAt.add (((ww j a).mul (ww j j)).div ((du j).const_mul 4) (by simp [nn j])))
    rw [show deriv (fun t=>forwardBlock (g j t) a j) 0=_ from h.deriv]
    simp only [base];dsimp only [D,w,u];field_simp [nz];ring
  have sq : sa=2*(∑ j : Fin 2,w j*b a j) := by
    have h:=HasDerivAt.sum (u:=Finset.univ) fun j _=>(ww a j).pow 2
    change deriv (fun t=>gradientSquare (g a t)) 0=_
    rw [show deriv (fun t=>gradientSquare (g a t)) 0=_ from h.deriv]
    simp [base,Finset.mul_sum,w,mul_assoc];ring
  have rev (j : Fin 2) : deriv (fun t=>inverseBlock (g j t) a j) 0=
      (if a=j then dg j else 0)-(w j*weightedShape G a j+u*D j) := by
    have eq : (fun t=>inverseBlock (g j t) a j) =ᶠ[𝓝 0] fun t=>
        (if a=j then (g j t 0 0)^2*(angularShape (g j t)).trace else 0)-g j t 0 0*weightedShape (g j t) a j := by
      filter_upwards [metric j,(smooth j 0 0).continuousAt.eventually_ne (nn j)] with t mt z
      exact block_as_difference _ mt.1 mt.2.1 z _ _
    rw [eq.deriv_eq]
    by_cases aj : a=j
    · simp only [if_pos aj];rw [((ga j).hasDerivAt.sub ((du j).mul (wd j a j).hasDerivAt)).deriv,base]
    · simp only [if_neg aj];rw [((hasDerivAt_const 0 (0:ℝ)).sub ((du j).mul (wd j a j).hasDerivAt)).deriv,base]
  have gauge : deriv (fun t=>inverseGauge L (g a t)) 0=dg a-3*L*w a/2+3*u*w a/2 := by
    have h:=((ga a).hasDerivAt.sub (((du a).const_mul (3*L)).div_const 2)).add ((((du a).pow 2).const_mul 3).div_const 4)
    rw [show deriv (fun t=>inverseGauge L (g a t)) 0=_ from h.deriv]
    simp [dg,u,w,base];ring
  have data:= (metric 0).self_of_nhds
  rw [base] at data
  have ht:=shape_inverse_trace G data.1 data.2.1 nz
  have inv : H⁻¹.mulVec w a=u^3*(H.trace*w a-H.mulVec w a) := by
    rw [ht.1,smul_mulVec_assoc,sub_mulVec,smul_mulVec_assoc,one_mulVec];rfl
  have tr : H.trace=L/u-1-s/(4*u^2) := ht.2.trans (by rw [data.2.2])
  change (∑ j,b j j)=P₀-6*u at poisson
  have hs : ∀ i j,b i j=b j i :=symHess
  have nn' : u≠0:=nz
  have xval : X=D 0+D 1 := by simp only [X,D,Fin.sum_univ_two]
  have sval : s=(w 0)^2+(w 1)^2 := by simp only [s,gradientSquare,w,Fin.sum_univ_two]
  have pval : P₀=b 0 0+b 1 1+6*u := by rw [Fin.sum_univ_two] at poisson;linarith
  have wt (j) : weightedShape G a j=u*H a j:=rfl
  have hv : H.mulVec w a=H a 0*w 0+H a 1*w 1 := by simp [mulVec,dotProduct,Fin.sum_univ_two]
  constructor
  · rw [xval,pval,sval,sq]
    simp only [Fin.sum_univ_two,fwd]
    rw [hs 0 a,hs 1 a];field_simp [nn'];ring
  · rw [xval,gauge,inv,tr,hv]
    simp only [Fin.sum_univ_two,rev,wt]
    fin_cases a <;> simp only [if_true,if_false,Fin.isValue] <;>
      norm_num <;> field_simp [nn'] <;> ring

end
end Ericksen.Plane.Dilation
