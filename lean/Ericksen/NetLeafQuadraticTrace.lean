import Ericksen.PhysicalNetLeafEquations
import Ericksen.KillingTangentProfile
namespace Ericksen.OneTwist
open Set Filter Topology Polynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A coordinate line through a net point. -/
def netLeafLine (p : V) (i : Fin 3) (t : ℝ) : V := p+t • basisVector i

/-- Velocity of the actual coordinate line is the indicated coordinate vector. -/
theorem net_leaf_line_jet (p : V) (i : Fin 3) (t : ℝ) :
    HasDerivAt (netLeafLine p i) (basisVector i) t := by
  simpa only [netLeafLine,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (basisVector i)).const_add p

/-- At time zero the coordinate line approaches its base point. -/
theorem net_leaf_line_tendsto (p : V) (i : Fin 3) : Tendsto (netLeafLine p i) (𝓝 0) (𝓝 p) := by
  simpa [netLeafLine] using (net_leaf_line_jet p i 0).continuousAt.tendsto

/-- A zero coordinate derivative fixes the value on the line germ. -/
theorem net_leaf_line_constant {g : V → ℝ} {p : V} (i : Fin 3)
    (law : ∀ᶠ x in 𝓝 p,DifferentiableAt ℝ g x ∧ pd i g x=0) :
    ∀ᶠ t in 𝓝 (0:ℝ),g (netLeafLine p i t)=g p := by
  have along := (net_leaf_line_tendsto p i).eventually law
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp along
  have at0 : 0∈Ioo a b:=⟨ha,hb⟩
  have c:=null_interval_constant (f:=g ∘ netLeafLine p i) at0 (fun t ht=>by
    obtain ⟨dg,z⟩:=sub ht
    exact (dg.hasFDerivAt.comp_hasDerivAt t (net_leaf_line_jet p i t)).congr_deriv z)
  filter_upwards [Ioo_mem_nhds ha hb] with t ht
  simpa [Function.comp_def,netLeafLine] using c t ht

/-- The trace with prescribed constant second derivative is one polynomial
on an interval through the mark, with the correct nonzero leading term. -/
theorem net_leaf_line_polynomial {w : V → ℝ} {p : V} (i : Fin 3) (a : ℝ)
    (sm : ∀ᶠ x in 𝓝 p,ContDiffAt ℝ ∞ w x)
    (curv : ∀ᶠ t in 𝓝 (0:ℝ),pd i (pd i w) (netLeafLine p i t)=a) :
    ∃ W : ℝ[X], W.natDegree≤2 ∧ (a≠0 → W.natDegree=2) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), W.eval t=w (netLeafLine p i t) := by
  let line:=netLeafLine p i
  let U:=w ∘ line
  have reg := (net_leaf_line_tendsto p i).eventually sm
  have der : ∀ᶠ t in 𝓝 (0:ℝ),deriv U t=pd i w (line t) :=
    reg.mono fun t ht=>((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (net_leaf_line_jet p i t)).deriv
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp (reg.and (curv.and der.eventually_nhds))
  obtain ⟨m,c,eq⟩:=tangent_quadratic_profile (U:=U) (h:=a/2)
    (fun t ht=>((sub ht).1.differentiableAt (by decide)).comp t (net_leaf_line_jet p i t).differentiableAt)
    (fun t ht=>by
      obtain ⟨smooth,z,localDer⟩:=sub ht
      have jet:=((pd_smooth smooth i).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (net_leaf_line_jet p i t)
      apply (jet.congr_of_eventuallyEq localDer).congr_deriv
      change pd i (pd i w) (line t)=_
      rw [z];ring)
  let Q : ℝ[X]:=C (a/2)*X^2+(C m*X+C c)
  have low : (C m*X+C c : ℝ[X]).natDegree≤1 := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  refine ⟨Q,(natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) (by omega)),?_,?_⟩
  · intro nz
    have lead:=natDegree_C_mul_X_pow 2 (a/2) (div_ne_zero nz (by norm_num))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans lead
  · filter_upwards [Ioo_mem_nhds hl hr] with t ht
    change Q.eval t=U t
    rw [eq _ ht];simp [Q];ring
end
end Ericksen.OneTwist
