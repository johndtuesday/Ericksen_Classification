import Ericksen.ScrewWordRotation
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Screw equivariance at every order. The axial word is multiplied by the actual normalized source pitch. -/
theorem actual_screw_word_angular {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (w : List (Fin 3)) (i j : Fin 3) :
    screwWord d G (1::w) i j x + x (.inr 0)/Real.sqrt G*screwWord d G (2::w) i j x =
    turnWord w i j (fun v a b=>screwWord d G v a b x) := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  let G := dot s.spin s.spin
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let o := f.chart.base.coords
  let F := fun v i j=>rulerWord D (fun y=>sourceGram f D y i j) v
  let ω := Real.sqrt G
  let x := screwStateMark f s t r
  have read (v a b) : screwWord d G v a b x=r^v.length*F v a b o :=
    screw_word_original f pos inj s t ss push axis pr rad v a b
  have terms := turn_word_congr w i j (F:=fun v a b=>screwWord d G v a b x)
    (H:=fun v a b=>r^w.length*F v a b o) (fun v grade a b=>by dsimp only; rw [read,grade])
  have arm := pitched_cartesian_arm f pos inj s ss pr (0:V)
  simp only [ruler_point_zero,Pi.zero_apply,add_zero,one_smul,zero_smul,sub_zero] at arm
  have law := (screw_word_turn_germ f s t pr ss pos inj push w i j).self_of_nhds
  change fderiv ℝ (F w i j) o (s.field o)=ω*turnWord w i j (fun v a b=>F v a b o) at law
  change s.field o=(ω*r) • D 1+screwSignedPitch s • D 2 at arm
  rw [arm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at law
  have nz : ω≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm)))).ne'
  change screwWord d G (1::w) i j x + (screwSignedPitch s/r)/ω*screwWord d G (2::w) i j x=_
  rw [terms,turn_word_scale,read,read]
  change r^(w.length+1)*fderiv ℝ (F w i j) o (D 1)+_*(r^(w.length+1)*fderiv ℝ (F w i j) o (D 2))=_
  field_simp [pr.ne',nz]; rw [pow_succ]; linear_combination r^w.length*r*law

/-- Linearized equivariance keeps the inhomogeneous axial word of the base tensor, including at singular points. -/
theorem tangent_screw_word_angular {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v))
    (w : List (Fin 3)) (i j : Fin 3) :
    let o := pureCoreInclusion v
    let W := fun a b c=>fderiv ℝ (screwWord d G a b c) o u.val
    W (1::w) i j+u.val (.inr 0)/Real.sqrt G*screwWord d G (2::w) i j o=turnWord w i j W := by
  intro o W
  let p := (ContinuousLinearMap.proj (.inr 0) : E₂₂ →L[ℝ] ℝ)
  let F := screwWord d G
  have an := screw_word_analytic d G
  have ap : AnalyticAt ℝ (fun x=>p x/Real.sqrt G) o := by simpa only [div_eq_mul_inv] using (p.analyticAt o).mul (analyticAt_const (v:=(Real.sqrt G)⁻¹))
  have aa := an (1::w) i j o
  have ax := an (2::w) i j o
  have eq := scalar_tangent_identity u.property (aa.add (ap.mul ax)) (turn_word_analytic w i j (fun a b c=>an a b c o))
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_screw_word_angular pos inj hx w i j)
  change fderiv ℝ (fun x=>screwWord d G (1::w) i j x+p x/Real.sqrt G*screwWord d G (2::w) i j x) o u.val = fderiv ℝ (fun x=>turnWord w i j (fun a b c=>screwWord d G a b c x)) o u.val at eq
  rw [(aa.differentiableAt.hasFDerivAt.add (ap.differentiableAt.hasFDerivAt.mul ax.differentiableAt.hasFDerivAt)).fderiv,
    turn_word_derivative w i j (fun a b c=>(an a b c o).differentiableAt)] at eq
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at eq
  have dp : fderiv ℝ (fun x=>p x/Real.sqrt G) o = (Real.sqrt G)⁻¹ • p := by
    simpa only [div_eq_mul_inv,mul_comm,smul_eq_mul] using ((p.hasFDerivAt (x:=o)).const_smul ((Real.sqrt G)⁻¹)).fderiv
  have p0 : p o=0 := rfl
  change W (1::w) i j+(p o/Real.sqrt G*W (2::w) i j+F (2::w) i j o*fderiv ℝ (fun x=>p x/Real.sqrt G) o u.val)=_ at eq
  rw [p0,zero_div,zero_mul,zero_add,dp] at eq
  convert eq using 1 <;> simp [W,F,p,div_eq_mul_inv,mul_comm,mul_left_comm]

end
end Ericksen.Plane.CylinderModes
