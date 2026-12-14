import Ericksen.PrincipalSurfaceGauss
import Ericksen.PrincipalProduct

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vanishing in the two parameter directions fixes a Cartesian reading
throughout any connected open surface patch. -/
theorem constant_surface_reading {U : Set P} (op : IsOpen U) (conn : IsPreconnected U)
    {F : P→E} (reg : ∀ z∈U,DifferentiableAt ℝ F z) (zero : ∀ z∈U,∀ i,surfacePartial i F z=0)
    {w z : P} (hw : w∈U) (hz : z∈U) : F z=F w := by
  apply op.is_const_of_fderiv_eq_zero (𝕜:=ℝ) conn (fun x hx=>(reg x hx).differentiableWithinAt) _ hz hw
  intro x hx;ext v
  have ex : v=v 0 • basisVector 0+v 1 • basisVector 1:=by
    ext i;fin_cases i <;> simp [basisVector]
  calc fderiv ℝ F x v=fderiv ℝ F x (v 0 • basisVector 0+v 1 • basisVector 1):=congrArg _ ex
       _=0:=by
         rw [map_add,map_smul,map_smul]
         change v 0 • surfacePartial 0 F x+v 1 • surfacePartial 1 F x=0
         rw [zero x hx 0,zero x hx 1,smul_zero,smul_zero,add_zero]

/-- In the rank-one case the zero-curvature unit principal tangent is one
fixed Cartesian axis throughout the connected patch, with either labeling. -/
theorem principal_net_axis {U : Set P} {X : P→V} {e : Fin 3→P→V} {h : Fin 2→P→ℝ} {k : Fin 2→ℝ}
    (a : ConstantPrincipalNet U X e h k) (op : IsOpen U) (conn : IsPreconnected U)
    (diff : k 0≠k 1) {j : Fin 2} (flat : k j=0) {w z : P} (hw : w∈U) (hz : z∈U) :
    e j.castSucc z=e j.castSucc w := by
  apply constant_surface_reading op conn (fun x hx=>(a.frame _ x hx).differentiableAt (by decide)) _ hw hz
  intro x hx i
  by_cases eq : i=j
  · subst i;rw [principal_net_tangent_rate a op hx diff,flat,zero_mul,zero_smul]
  · exact (principal_net_cross_rates a op hx (by
      fin_cases i <;> fin_cases j <;> first | exact diff | exact diff.symm | exact (eq rfl).elim)).2

/-- A regular orthogonal principal net with distinct constant curvatures and
one zero curvature lies on a circular cylinder with one fixed axis line.
The same axis works for every signed normal offset. The radius of the
original patch is the reciprocal absolute nonzero curvature. -/
theorem principal_net_cylinder {U : Set P} {X : P→V} {e : Fin 3→P→V} {h : Fin 2→P→ℝ} {k : Fin 2→ℝ}
    (a : ConstantPrincipalNet U X e h k) (op : IsOpen U) (conn : IsPreconnected U)
    (diff : k 0≠k 1) {i j : Fin 2} (nz : k i≠0) (flat : k j=0) {w : P} (hw : w∈U) :
    ∃ C T : V,dot T T=1 ∧ ∀ z∈U,∃ s : ℝ,dot T (e 2 z)=0 ∧
      ∀ ρ : ℝ,X z+ρ • e 2 z=C+s • T+(ρ-(k i)⁻¹) • e 2 z ∧
        dot (X z+ρ • e 2 z-(C+s • T)) (X z+ρ • e 2 z-(C+s • T))=(ρ-(k i)⁻¹)^2 := by
  let T:=e j.castSucc w
  let A:=fun z=>X z+(k i)⁻¹ • e 2 z
  have unit : dot T T=1:=by simpa [T] using a.unit w hw j.castSucc j.castSucc
  have Pzero : foot T T=0:=by
    change T-((dot T T)⁻¹*axisForm T T) • T=0;rw [axisForm_apply,unit];simp
  have smooth (z) (hz : z∈U) := (a.position z hz).differentiableAt (by decide) |>.add
    (((a.frame 2 z hz).differentiableAt (by decide)).const_smul ((k i)⁻¹))
  have eq (z) (hz : z∈U) : foot T (A z)=foot T (A w) := by
    apply constant_surface_reading op conn (F:=fun z=>foot T (A z)) (fun t ht=>(foot T).differentiableAt.comp t (smooth t ht)) _ hw hz
    intro t ht l
    have d:=((a.position t ht).differentiableAt (by decide)).hasFDerivAt.add
      (((a.frame 2 t ht).differentiableAt (by decide)).hasFDerivAt.const_smul ((k i)⁻¹))
    have proj:=DFunLike.congr_fun (((foot T).hasFDerivAt.comp t d).fderiv) (basisVector l)
    change surfacePartial l (fun z=>foot T (A z)) t=foot T (surfacePartial l X t+(k i)⁻¹ • surfacePartial l (e 2) t) at proj
    rw [proj,a.shape l t ht,smul_smul]
    have ij : i≠j:=fun v=>nz (v ▸ flat)
    have cases : l=i ∨ l=j:=by fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (ij rfl).elim
    rcases cases with rfl|rfl
    · simp [nz]
    · rw [flat,neg_zero,mul_zero,zero_smul,add_zero,a.tangent _ t ht,principal_net_axis a op conn diff flat hw ht,map_smul,Pzero,smul_zero]
  refine ⟨foot T (A w),T,unit,?_⟩
  intro z hz;refine ⟨height T (A z),?_,?_⟩
  · rw [show T=e j.castSucc z from (principal_net_axis a op conn diff flat hw hz).symm]
    have ne : j.castSucc≠(2:Fin 3):=by fin_cases j <;> decide
    simpa only [if_neg ne,dot] using a.unit z hz j.castSucc 2
  have line : A z=foot T (A w)+height T (A z) • T:=by
    rw [←eq z hz];change A z=(A z-height T (A z) • T)+_;abel
  intro ρ
  have x : X z+ρ • e 2 z=A z+(ρ-(k i)⁻¹) • e 2 z:=by dsimp [A];rw [sub_smul];abel
  rw [line] at x
  refine ⟨x,?_⟩;rw [x,add_sub_cancel_left]
  change dotProduct (_ • _) (_ • _)=_
  have n : dotProduct (e 2 z) (e 2 z)=1:=by simpa using a.unit z hz 2 2
  rw [smul_dotProduct,dotProduct_smul,n];simp [smul_eq_mul,pow_two]

end
end Ericksen.Variable
