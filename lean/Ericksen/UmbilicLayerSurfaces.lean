import Ericksen.DirectorFrameReadings
namespace Ericksen.Variable
open Set Filter Topology Ericksen.Local Ericksen.Frame
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a connected open parametrized surface with constant umbilic
curvature k, the vector N + k X is one fixed Cartesian vector. -/
theorem umbilic_normal_center {U : Set E} (op : IsOpen U) (conn : IsPreconnected U)
    {X N : E → V} {k : ℝ} (law : ∀ x∈U,DifferentiableAt ℝ X x ∧ DifferentiableAt ℝ N x ∧
      fderiv ℝ N x=(-k) • fderiv ℝ X x) {x y : E} (hx : x∈U) (hy : y∈U) :
    N y+k • X y=N x+k • X x := by
  let F:=fun x=>N x+k • X x
  have deriv (z) (hz : z∈U) : HasFDerivAt (𝕜:=ℝ) F 0 z := by
    obtain ⟨dx,dn,eq⟩:=law z hz
    have e:=dn.hasFDerivAt.add (dx.hasFDerivAt.const_smul k)
    rw [eq] at e
    have cancel : (-k) • fderiv ℝ X z+k • fderiv ℝ X z=0 := by rw [←add_smul,neg_add_cancel,zero_smul]
    rw [cancel] at e
    exact e
  exact op.is_const_of_fderiv_eq_zero conn (fun z hz=>(deriv z hz).differentiableAt.differentiableWithinAt)
    (fun {_} hz=>(deriv _ hz).fderiv) hy hx

/-- A constant umbilic surface and all its signed parallel offsets lie on
planes if k = 0 and on spheres with the same center if k is nonzero.
The offset may include a collapsed sphere. -/
theorem umbilic_parallel_layers {U : Set E} (op : IsOpen U) (conn : IsPreconnected U)
    {X N : E → V} {k : ℝ} (reg : ∀ x∈U,DifferentiableAt ℝ X x ∧ DifferentiableAt ℝ N x ∧
      fderiv ℝ N x=(-k) • fderiv ℝ X x)
    (normal : ∀ x∈U,dot (N x) (N x)=1 ∧ ∀ h,dot (N x) (fderiv ℝ X x h)=0)
    {z : E} (hz : z∈U) :
    (k=0 → ∀ x∈U,N x=N z ∧ ∀ ρ : ℝ,dot (N z) (X x+ρ • N x)=dot (N z) (X z)+ρ) ∧
    (k≠0 → ∃ C : V,∀ x∈U,∀ ρ : ℝ,X x+ρ • N x=C+(ρ-k⁻¹) • N x ∧
      dot (X x+ρ • N x-C) (X x+ρ • N x-C)=(ρ-k⁻¹)^2) := by
  have fixed (x) (hx : x∈U) := umbilic_normal_center op conn reg hz hx
  constructor
  · intro zero
    have same (x) (hx : x∈U) : N x=N z := by simpa [zero] using fixed x hx
    let F:=fun x=>axisForm (N z) (X x)
    have rate (x) (hx : x∈U) : HasFDerivAt (𝕜:=ℝ) F 0 x := by
      have d:=(axisForm (N z)).hasFDerivAt.comp x (reg x hx).1.hasFDerivAt
      convert d using 1
      ext h;change 0=axisForm (N z) (fderiv ℝ X x h);rw [axisForm_apply,←same x hx];exact ((normal x hx).2 h).symm
    intro x hx
    have loc:=op.is_const_of_fderiv_eq_zero conn (fun y hy=>(rate y hy).differentiableAt.differentiableWithinAt)
      (fun {_} h=>(rate _ h).fderiv) hx hz
    change axisForm (N z) (X x)=axisForm (N z) (X z) at loc
    rw [axisForm_apply,axisForm_apply] at loc
    refine ⟨same x hx,fun ρ=>?_⟩;rw [same x hx]
    change dotProduct _ (_+_)=_
    rw [dotProduct_add,dotProduct_smul,show dotProduct (N z) (N z)=1 from (normal z hz).1]
    change dot (N z) (X x)+ρ*1=_;rw [loc,mul_one]
  · intro nz
    let C:=X z+k⁻¹ • N z
    refine ⟨C,fun x hx ρ=>?_⟩
    have eq:=congrArg (fun v : V=>k⁻¹ • v) (fixed x hx)
    simp only [smul_add,smul_smul,inv_mul_cancel₀ nz,one_smul] at eq
    have lat : X x+ρ • N x=C+(ρ-k⁻¹) • N x := by
      unfold C;rw [sub_smul];abel_nf at eq ⊢
      linear_combination (norm:=abel) eq
    refine ⟨lat,?_⟩
    rw [lat,add_sub_cancel_left];change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (N x) (N x)=1 from (normal x hx).1]
    simp [pow_two]
end
end Ericksen.Variable
