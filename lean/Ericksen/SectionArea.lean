import Ericksen.MeasuredDevelopment

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def planeArea (E : P →L[ℝ] V) (v : V) := dot v (crossProduct (E (basisVector 0)) (E (basisVector 1)))

theorem section_area_change (E : P →L[ℝ] V) (v : V) (a b : P) :
    dot v (crossProduct (E a) (E b))=(a 0*b 1-a 1*b 0)*planeArea E v := by
  have dec (w : P) : w=w 0 • basisVector 0+w 1 • basisVector 1 := by funext i; fin_cases i <;> simp [basisVector]
  conv_lhs => rw [dec a,dec b,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp [planeArea,dot,Fin.sum_univ_three,crossProduct]; ring

/-- Squared oriented area in a normal scaled Euclidean plane, including
its orbit velocity factor. -/
theorem SectionDevelopment.area_sq {c s M L} (w : SectionDevelopment c s M L) :
    (planeArea w.plane w.velocity)^2=w.factor^2*dot w.velocity w.velocity := by
  let a := w.plane (basisVector 0)
  let b := w.plane (basisVector 1)
  let v := w.velocity
  let A : Mat := fun i => ![a i,b i,v i]
  have e (i j : Fin 3) : (A.transpose*A) i j=dot (A.transpose i) (A.transpose j) := rfl
  have hs : dot a a=w.factor ∧ dot b b=w.factor ∧ dot a b=0 ∧ dot v a=0 ∧ dot v b=0 := by
    simp [a,b,v,w.inner,basisVector,w.normal]
  have comm (u w : V) : dot u w=dot w u := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have gram : A.transpose*A=diagonal ![w.factor,w.factor,dot v v] := by
    ext i j; rw [e]; fin_cases i <;> fin_cases j
    · exact hs.1
    · exact hs.2.2.1
    · exact (comm a v).trans hs.2.2.2.1
    · exact (comm b a).trans hs.2.2.1
    · exact hs.2.1
    · exact (comm b v).trans hs.2.2.2.2
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2
    · rfl
  have det : A.det=planeArea w.plane v := by simp [A,a,b,planeArea,det_fin_three,dot,Fin.sum_univ_three,crossProduct]; ring
  have ge := congrArg Matrix.det gram
  simpa [det_mul,det_transpose,det,det_diagonal,Fin.prod_univ_three,pow_two,mul_assoc,v] using ge

/-- Jacobian determinant of the developed log-polar map in the actual
label order, with the sign of the angular frequency retained. -/
theorem planar_area (M L : ℝ) (x : P) :
    DifferentiableAt ℝ (planar M L) x ∧
    (dir (basisVector 0) (planar M L) x 0*dir (basisVector 1) (planar M L) x 1-
     dir (basisVector 0) (planar M L) x 1*dir (basisVector 1) (planar M L) x 0)=Real.exp (2*x 0)*M := by
  let π := fun i : Fin 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 2 => ℝ) i
  let u := M*x 1+L*x 0
  have pr (i : Fin 2) := (π i).hasFDerivAt (x := x)
  have ang := ((pr 1).const_mul M).add ((pr 0).const_mul L)
  have rad := (Real.hasDerivAt_exp _).comp_hasFDerivAt x (pr 0)
  have d₀ := rad.mul ((Real.hasDerivAt_cos _).comp_hasFDerivAt x ang)
  have d₁ := rad.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt x ang)
  have df : DifferentiableAt ℝ (planar M L) x := differentiableAt_pi.mpr (fun i => by
    fin_cases i; exact d₀.differentiableAt; exact d₁.differentiableAt)
  have coord (j i : Fin 2) : dir (basisVector i) (planar M L) x j=fderiv ℝ (fun y => planar M L y j) x (basisVector i) :=
    (DFunLike.congr_fun (hasFDerivAt_pi'.mp df.hasFDerivAt j).fderiv _).symm
  refine ⟨df,?_⟩
  simp only [coord,show fderiv ℝ (fun y => planar M L y 0) x=_ from d₀.fderiv,
    show fderiv ℝ (fun y => planar M L y 1) x=_ from d₁.fderiv]
  rw [two_mul,Real.exp_add]
  simp [π,basisVector]; linear_combination Real.exp (x 0)^2*M*Real.sin_sq_add_cos_sq (M*x 1+L*x 0)

theorem SectionDevelopment.density_limit {c s M L} (w : SectionDevelopment c s M L)
    (small : Tendsto (fun n => (s n).scale) atTop (𝓝 0)) {x} (hx : x∈c.patch) :
    Tendsto (fun n => (s n).density x) atTop (𝓝 (Real.exp (2*x 0)*M*planeArea w.plane w.velocity)) := by
  let q := fun n => sectionZoom (s n) (s n)
  let r := w.ruler q (fun _ => rfl)
  have v := ruler_velocity_limit r small hx
  have vel : Tendsto (fun n => (s n).velocity x) atTop (𝓝 w.velocity) := by
    simpa only [show ∀ n, r.sectionAt n=s n from w.section_eq (fun _ => rfl)] using v
  let f := fun y => w.plane (planar M L y-planar M L c.base)
  let J := fun i => dir (basisVector i) (planar M L) x
  have d := w.plane.hasFDerivAt.comp x ((planar_area M L x).1.hasFDerivAt.sub_const (planar M L c.base))
  have lim (i) : Tendsto (fun n => (s n).tangent i x) atTop (𝓝 (w.plane (J i))) := by
    have df := derivative_limit_of_jets Metric.isOpen_ball w.positions.lower.lower.lower w.displacement_limit hx
    have ev := (ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp df
    change Tendsto _ _ (𝓝 (fderiv ℝ f x (basisVector i))) at ev
    rwa [show fderiv ℝ f x=_ from d.fderiv] at ev
  have cont : Continuous (fun z : V × V × V => dot z.1 (crossProduct z.2.1 z.2.2)) := by
    simp [dot,Fin.sum_univ_three,crossProduct]; fun_prop
  have tot := cont.continuousAt.tendsto.comp (vel.prodMk_nhds ((lim 0).prodMk_nhds (lim 1)))
  change Tendsto (fun n => (s n).density x) atTop (𝓝 (dot w.velocity (crossProduct (w.plane (J 0)) (w.plane (J 1))))) at tot
  rwa [section_area_change,show J 0 0*J 1 1-J 0 1*J 1 0=Real.exp (2*x 0)*M from (planar_area M L x).2] at tot

end
end Ericksen.Phase
