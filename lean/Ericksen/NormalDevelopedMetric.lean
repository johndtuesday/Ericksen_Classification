import Ericksen.NormalLapseHessian
import Ericksen.UniaxialSpectralDirector
namespace Ericksen.Repeated
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Bilinear strain reading of a uniaxial Euclidean development on arbitrary vectors. -/
theorem normal_developed_pair {F : V → V} {x n : V} {t : ℝ} (df : DifferentiableAt ℝ F x)
    (metric : pullMetric F x=1+(t^2-1) • vecMulVec n n) (u v : V) :
    dot (fderiv ℝ F x u) (fderiv ℝ F x v)=dot u v+(t^2-1)*dot n u*dot n v := by
  have fv (w : V) : fderiv ℝ F x w=(chartJac F x).mulVec w := by rw [chartJac_eq df,mat_action]
  change dotProduct _ _=_
  rw [fv,fv,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,←pullMetric,metric,add_mulVec,
    one_mulVec,smul_mulVec_assoc,line_dyad_action,add_dotProduct,smul_dotProduct,smul_dotProduct]
  change dot u v+(t^2-1)*(dot n u*dot n v)=_;ring

/-- The relative normal scale ensures the second Euclidean development is an immersion. -/
theorem normal_development_injective {F : V → V} {x n : V} {t : ℝ} (pos : 0<t) (unit : dot n n=1)
    (df : DifferentiableAt ℝ F x) (metric : pullMetric F x=1+(t^2-1) • vecMulVec n n) :
    Function.Injective (fderiv ℝ F x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have per:=normal_developed_pair df metric n v
  rw [hv,show dot (fderiv ℝ F x n) 0=0 from dotProduct_zero _,unit] at per
  have z : t^2*dot n v=0 := by linarith only [per]
  have orth:=(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ pos.ne')
  have h:=normal_developed_pair df metric v v
  rw [hv,show dot (0:V) 0=0 from dotProduct_zero _,orth,mul_zero,add_zero] at h
  exact dotProduct_self_eq_zero.mp h.symm

/-- A single normal parametrization constructs the entire paired-coordinate
metric germ: the second parametrization is the actual composed development. -/
theorem paired_gram_from_normal_chart {X F n : V → V} {L : V → ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (sx : ContDiffAt ℝ 3 X z) (sf : ContDiffAt ℝ 3 F (X z))
    (metric : ∀ᶠ x in 𝓝 (X z),pullMetric F x=1+(t^2-1) • vecMulVec (n x) (n x))
    (cx : normalChart X (n ∘ X) L z) (imm : ∀ᶠ y in 𝓝 z,Function.Injective (fderiv ℝ X y)) :
    pairedNormalGram X (F ∘ X) L t z := by
  have ct:=sx.continuousAt.tendsto
  filter_upwards [sx.eventually (by decide),ct.eventually (sf.eventually (by decide)),
    ct.eventually metric,cx,imm] with y x f g c j
  have dx:=x.differentiableAt (by decide)
  have df:=f.differentiableAt (by decide)
  have pair (i k : Fin 3) : dot (pd i (F ∘ X) y) (pd k (F ∘ X) y)=
      dot (pd i X y) (pd k X y)+(t^2-1)*dot (n (X y)) (pd i X y)*dot (n (X y)) (pd k X y) := by
    simpa only [pd,fderiv_comp y df dx,ContinuousLinearMap.comp_apply] using normal_developed_pair df g (pd i X y) (pd k X y)
  have vel : pd 0 X y=L y • n (X y):=c.2.2.1
  have unit : dot (n (X y)) (n (X y))=1:=c.2.1
  have normal : dot (n (X y)) (pd 0 X y)=L y := by
    rw [vel,show dot (n (X y)) (L y • n (X y))=L y*dot (n (X y)) (n (X y)) from dotProduct_smul ..,unit,mul_one]
  have speed : dot (pd 0 X y) (pd 0 X y)=(L y)^2 := by
    calc
      _=L y*dot (n (X y)) (pd 0 X y) := by
        conv_lhs => lhs; rw [vel]
        exact smul_dotProduct ..
      _=_ := by rw [normal];ring
  have orth (i : Fin 3) (hi : i≠0) : dot (n (X y)) (pd i X y)=0:=c.2.2.2 i hi
  refine ⟨c.1,j,?_,speed,?_,?_,?_⟩
  · rw [fderiv_comp y df dx];exact (normal_development_injective pos unit df g).comp j
  · rw [pair,speed,normal];ring
  · intro i hi
    have z0 : dot (pd 0 X y) (pd i X y)=0 := by rw [vel]; exact (smul_dotProduct ..).trans (by rw [show dotProduct (n (X y)) (pd i X y)=0 from orth i hi,smul_zero])
    exact ⟨z0,by rw [pair,z0,orth i hi,mul_zero,add_zero]⟩
  · intro i j hi hj;rw [pair,orth i hi,mul_zero,zero_mul,add_zero]

end
end Ericksen.Repeated
