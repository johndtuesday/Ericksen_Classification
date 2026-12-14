import Ericksen.LeafCartesianCylinders

namespace Ericksen.OneTwist
open Filter Set Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
noncomputable section

/-- The two Cartesian tangents of the given section and its actual Killing
velocity, as the three columns whose dot products the metric measures. -/
def cartesianLeafColumn (f : P → V) (S : Generator 0) (y : P) : Fin 3 → V :=
  ![fderiv ℝ f y (basisVector 0),fderiv ℝ f y (basisVector 1),S.field (f y)]

/-- Differentiating an actual cylindrical placement gives the rotated
radial, tangential, and axial column, including the radial length multiplier. -/
theorem cylindrical_section_derivative {r θ h : P → ℝ} {p : P}
    (hr : DifferentiableAt ℝ r p) (ht : DifferentiableAt ℝ θ p) (hh : DifferentiableAt ℝ h p)
    (i : Fin 2) : fderiv ℝ (fun y => cyl (r y) (θ y) (h y)) p (basisVector i)=
      (F3.rotation (θ p)).mulVec ![partial₂ i r p,r p*partial₂ i θ p,partial₂ i h p] := by
  let C := fun y => cyl (r y) (θ y) (h y)
  have sc := hr.hasFDerivAt.mul ((Real.hasDerivAt_cos _).comp_hasFDerivAt p ht.hasFDerivAt)
  have ss := hr.hasFDerivAt.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt p ht.hasFDerivAt)
  have df : HasFDerivAt C (ContinuousLinearMap.pi (![_,_,fderiv ℝ h p] : Fin 3 → P →L[ℝ] ℝ)) p :=
    hasFDerivAt_pi.mpr (fun j => by fin_cases j;exact sc;exact ss;exact hh.hasFDerivAt)
  change fderiv ℝ C p _=_
  rw [df.fderiv];funext j;fin_cases j <;>
    simp [F3.rotation,Matrix.mulVec,dotProduct,Fin.sum_univ_three,partial₂,ContinuousLinearMap.pi_apply] <;> ring

/-- Actual Euclidean coordinates of a regular screw section recover the
full Gram matrix, including the section-generator cross terms. -/
theorem cartesian_columns_screw_gram {f : P → V} {p : P} {g : Motion} {S : Generator 0}
    {r θ h : P → ℝ} {speed τ : ℝ}
    (dr : DifferentiableAt ℝ r p) (dt : DifferentiableAt ℝ θ p) (dh : DifferentiableAt ℝ h p)
    (field : ∀ a,S.field (g.act a)=g.Q.mulVec (speed • crossProduct (basisVector 2) a+τ • basisVector 2))
    (loc : ∀ᶠ y in 𝓝 p,f y=g.act (cyl (r y) (θ y) (h y))) (i j : Fin 3) :
    screwSectionGram r θ h speed τ p i j=dot (cartesianLeafColumn f S p i) (cartesianLeafColumn f S p j) := by
  let J : Mat := !![partial₂ 0 r p,partial₂ 1 r p,0;r p*partial₂ 0 θ p,r p*partial₂ 1 θ p,r p*speed;
    partial₂ 0 h p,partial₂ 1 h p,τ]
  let C := fun y => cyl (r y) (θ y) (h y)
  have dc : DifferentiableAt ℝ C p := by
    apply differentiableAt_pi.mpr;intro k;fin_cases k
    · exact dr.mul ((Real.hasDerivAt_cos _).differentiableAt.comp _ dt)
    · exact dr.mul ((Real.hasDerivAt_sin _).differentiableAt.comp _ dt)
    · exact dh
  have der (k : Fin 2) : fderiv ℝ f p (basisVector k)=g.Q.mulVec ((F3.rotation (θ p)).mulVec
      ![partial₂ k r p,r p*partial₂ k θ p,partial₂ k h p]) := by
    have e : f =ᶠ[𝓝 p] g.act ∘ C := loc
    rw [e.fderiv_eq,fderiv_comp p (g.act_deriv _).differentiableAt dc,
      (g.act_deriv _).fderiv,ContinuousLinearMap.comp_apply,linear_apply]
    rw [show fderiv ℝ C p (basisVector k)=_ from cylindrical_section_derivative dr dt dh k]
  have vel : S.field (f p)=g.Q.mulVec ((F3.rotation (θ p)).mulVec ![0,r p*speed,τ]) := by
    rw [loc.self_of_nhds,field];congr 1
    ext k;fin_cases k <;> simp [cyl,F3.rotation,crossProduct,basisVector,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have col (k : Fin 3) : cartesianLeafColumn f S p k=
      g.Q.mulVec ((F3.rotation (θ p)).mulVec (J.transpose k)) := by
    fin_cases k
    · simpa [cartesianLeafColumn,J,Matrix.transpose,Matrix.of] using der 0
    · simpa [cartesianLeafColumn,J,Matrix.transpose,Matrix.of] using der 1
    · simpa [cartesianLeafColumn,J,Matrix.transpose,Matrix.of] using vel
  have orth {A : Mat} (o : A.transpose*A=1) (U V : Ericksen.Local.V) : dot (A.mulVec U) (A.mulVec V)=dot U V := by
    change dotProduct _ _=_;rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,o,one_mulVec];rfl
  rw [col,col,orth g.orthogonal,orth (F3.rotation_transpose_mul _)]
  rfl

/-- At any regular screw mark, full Cartesian section measurements imply
the cylindrical section predicate. The measured section, rotation axis, signed
pitch, and local angle are obtained from the placement and its Killing field. -/
theorem cartesian_leaf_measurements {f : P → V} {p : P} {E F b Q : P → ℝ} (S : Generator 0)
    (sf : ContDiffAt ℝ 2 f p) (off : S.rotation (S.field (f p))≠0)
    (meter : ∀ᶠ y in 𝓝 p,∀ i j,dot (cartesianLeafColumn f S y i) (cartesianLeafColumn f S y j)=
      leafSectionGram (E y) (F y) (b y) (Q y) i j) : hasScrewSection E F b Q p := by
  obtain ⟨g,r,θ,h,speed,τ,pos,rp,sr,st,sh,field,loc⟩:=cylindrical_leaf_coordinates sf S off
  refine ⟨r,θ,h,speed,τ,sr,st,sh,pos.ne',rp,?_⟩
  filter_upwards [sr.eventually (by norm_num),st.eventually (by norm_num),sh.eventually (by norm_num),
    eventually_eventually_nhds.mpr loc,meter] with y sy ty hy eq full
  ext i j
  exact (cartesian_columns_screw_gram (sy.differentiableAt (by norm_num)) (ty.differentiableAt (by norm_num))
    (hy.differentiableAt (by norm_num)) field eq i j).trans (full i j)

end
end Ericksen.OneTwist
