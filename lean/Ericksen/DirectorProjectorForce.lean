import Ericksen.DirectorFrameReadings
import Ericksen.FiniteChartGerms
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- A tensor with scalar background a and a rank-one director term of weight b. -/
def axialTensor (a b : ℝ) (m : V) : Mat := fun i j => (if i=j then a else 0)+b*m i*m j

/-- The Cartesian row divergence of a variable isotropic part plus a
weighted director projector, including both scalar derivatives. -/
theorem axial_tensor_divergence {a b : V → ℝ} {m : V → V} {x : V} (da : DifferentiableAt ℝ a x)
    (db : DifferentiableAt ℝ b x) (dm : DifferentiableAt ℝ m x) :
    divergence (fun y=>axialTensor (a y) (b y) (m y)) x =
      invariantGradient a x + (fderiv ℝ b x (m x)+b x*(jac m x).trace) • m x+
      b x • fderiv ℝ m x (m x) := by
  have comp (i : Fin 3) := hasFDerivAt_pi'.mp dm.hasFDerivAt i
  have entry (i j : Fin 3) : fderiv ℝ (fun y=>axialTensor (a y) (b y) (m y) i j) x (basisVector j)=
      (if i=j then pd j a x else 0)+pd j b x*m x i*m x j+b x*pd j m x i*m x j+b x*m x i*pd j m x j := by
    let base:=fun y=>if i=j then a y else 0
    have d : HasFDerivAt base (if i=j then fderiv ℝ a x else 0) x := by
      by_cases h : i=j <;> simp [base,h,da.hasFDerivAt,hasFDerivAt_const]
    have prod := d.add ((db.hasFDerivAt.mul (comp i)).mul (comp j))
    change fderiv ℝ (fun y=>base y + b y*m y i*m y j) x (basisVector j)=_
    rw [prod.fderiv]
    by_cases h : i=j <;> simp [h,pd,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] <;> ring
  rw [←mat_action, invariant_differential b]
  ext i; fin_cases i <;> simp [divergence,entry,Matrix.trace,Matrix.diag,Matrix.mulVec,dotProduct,
    invariantGradient,dot,Fin.sum_univ_three,jac,pd] <;> ring

/-- Unit length makes the acceleration orthogonal to the director and
separates the normal and tangential parts of a projector divergence. -/
theorem director_acceleration_perp {m : V → V} {x : V} (dm : DifferentiableAt ℝ m x)
    (unit : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1) : dot (m x) (fderiv ℝ m x (m x))=0 := by
  have h:=Ericksen.Tilt.dot_derivative m m m dm dm
  have eq : (fun y=>dot (m y) (m y)) =ᶠ[𝓝 x] fun _=>(1:ℝ) := unit
  have dz:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (m x)
  rw [fderiv_const] at dz
  change fderiv ℝ (fun y=>dot (m y) (m y)) x (m x)=dot (fderiv ℝ m x (m x)) (m x)+dot (m x) (fderiv ℝ m x (m x)) at h
  rw [show dot (fderiv ℝ m x (m x)) (m x)=dot (m x) (fderiv ℝ m x (m x)) by simp only [dot,mul_comm]] at h
  change _=0 at dz;linarith

/-- B.6: if a measured tensor has a variable eigenvalue of multiplicity two,
the principal gradient force splits into zero director divergence and pure
normal acceleration. The coefficient is obtained from the given scalar force. -/
theorem repeated_director_force_split {B : V → Mat} {u : V → ℝ} {m : V → V} {x : V} {p : ℝ}
    (du : DifferentiableAt ℝ u x) (dm : DifferentiableAt ℝ m x)
    (positive : 0<u x) (distinct : u x≠1)
    (unit : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1) (tangent : dot (m x) (invariantGradient u x)=0)
    (strain : ∀ᶠ y in 𝓝 x,B y=axialTensor (u y) ((u y)⁻¹^2-u y) (m y))
    (force : divergence B x=p • invariantGradient u x) :
    (jac m x).trace=0 ∧ fderiv ℝ m x (m x)=((p-1)/((u x)⁻¹^2-u x)) • invariantGradient u x := by
  let c:=fun y=>(u y)⁻¹^2-u y
  let g:=invariantGradient u x
  let h:=fderiv ℝ m x (m x)
  let t:=(jac m x).trace
  have dc : DifferentiableAt ℝ c x := ((du.inv positive.ne').pow 2).sub du
  have zero : fderiv ℝ u x (m x)=0 := by rw [invariant_differential];simpa only [dot,mul_comm] using tangent
  have dz : fderiv ℝ c x (m x)=0 := by
    let profile:=fun t : ℝ=>t⁻¹^2-t
    have dp : DifferentiableAt ℝ profile (u x) := ((differentiableAt_id.inv positive.ne').pow 2).sub differentiableAt_id
    change fderiv ℝ (profile ∘ u) x (m x)=0
    rw [fderiv_comp x dp du,ContinuousLinearMap.comp_apply,zero,map_zero]
  have ne : c x ≠ 0 := by
    intro e;change (u x)⁻¹^2-u x=0 at e;field_simp [positive.ne'] at e
    apply distinct; nlinarith [sq_nonneg (u x-1),sq_pos_of_pos positive,mul_self_nonneg (u x-1),mul_self_pos.mpr (sub_ne_zero.mpr distinct)]
  have eq:=force
  rw [divergence_of_germ strain,axial_tensor_divergence du dc dm,dz,zero_add] at eq
  change g+(c x*t) • m x+c x • h = p • g at eq
  have ac : dotProduct (m x) h=0 := director_acceleration_perp dm unit
  have test := congrArg (dotProduct (m x)) eq
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show dotProduct (m x) g=0 from tangent,
    show dotProduct (m x) (m x)=1 from unit.self_of_nhds,ac,mul_one,mul_zero,add_zero,zero_add] at test
  have t0 : t=0 := (mul_eq_zero.mp test).resolve_left ne
  rw [t0,mul_zero,zero_smul,add_zero] at eq
  refine ⟨t0,?_⟩;change h=((p-1)/c x) • g
  ext i;have e:=congrFun eq i
  change g i+c x*h i=p*g i at e
  change h i=((p-1)/c x)*g i;field_simp [ne];linarith

end
end Ericksen.Variable
