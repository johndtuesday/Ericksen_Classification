import Ericksen.ConstantLevelCylinder
import Ericksen.PhysicalNormalOffsets
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The unit normal in the direction of increasing physical invariant. -/
def increasingLevelNormal (u : V → ℝ) (x : V) : V :=
  (Real.sqrt (dot (invariantGradient u x) (invariantGradient u x)))⁻¹ • invariantGradient u x

/-- The actual marked level lies on one circular cylinder, with its axis
perpendicular to the increasing invariant normal. Both the axis and the center
are fixed in the original Euclidean space. -/
theorem physical_marked_cylinder {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (k : ℝ),dot Z Z=1 ∧ k≠0 ∧ ∀ᶠ x in 𝓝 z,u x=u z →
      dot Z (increasingLevelNormal u x)=0 ∧ ∃ t : ℝ,x=C+t • Z+(-k⁻¹) • increasingLevelNormal u x := by
  let base : V:=![0,0,u z]
  obtain ⟨X,hb,mark,sx,si,sg,forms,cols,rigid⟩:=physical_regular_leaf_rigidity patch
  let G:=fun y=>Real.sqrt (dot (invariantGradient u (X y)) (invariantGradient u (X y)))
  let N:=fun y=>increasingLevelNormal u (X y)
  let A:=fun y=>dot (pd 0 (X : V → V) y) (pd 2 (X : V → V) y)
  let D:=fun y=>dot (pd 1 (X : V → V) y) (pd 2 (X : V → V) y)
  let τ:=directorShear G A D
  let ℓ:=directorBend G A D
  let q:=(p (u z)-1)/((u z)⁻¹^2-u z)
  obtain ⟨_,_,pos,rank,active,r,pr,constant⟩:=rigid.self_of_nhds
  have lim : Tendsto X (𝓝 base) (𝓝 z):=mark ▸ sx.continuousAt.tendsto
  have nmatch : coordinateLevelNormal (X : V → V) G 1 =ᶠ[𝓝 base] N := by
    filter_upwards [cols,lim.eventually patch.2.2.2.2] with y h l
    unfold coordinateLevelNormal;rw [one_mul,h.1,h.2.1,(director_frame_metric l.2.2.1 l.2.2.2.1).2.2.2];rfl
  change scaledLeafForms (X : V → V) (coordinateLevelNormal X G 1) G (fun y=>q*G y) τ ℓ 1 1 base at forms
  have fix : scaledLeafForms X N (fun _=>G base) (fun _=>q*G base) (fun _=>τ base) (fun _=>ℓ base) 1 1 base := by
    filter_upwards [forms,nmatch,ball_mem_nhds base pr] with y h eq hy
    intro v
    have pts : (![y 0,y 1,base 2] : V)=y:=by ext i;fin_cases i <;> first | rfl | exact v.symm
    have coord:=(dist_pi_lt_iff pr).mp hy
    obtain ⟨g,_,t,l⟩:=constant _ (coord 0) _ (coord 1)
    change G ![y 0,y 1,base 2]=G base at g
    change τ ![y 0,y 1,base 2]=τ base at t
    change ℓ ![y 0,y 1,base 2]=ℓ base at l
    rw [pts] at g t l
    have hh:=h v
    dsimp only at hh ⊢
    simp only [eq,g,t,l] at hh
    exact hh
  have smg : ContDiffAt ℝ ∞ (fun y=>invariantGradient u (X y)) base:=
    ContDiffAt.comp (g:=invariantGradient u) (f:=(X : V → V)) base
      (mark.symm ▸ (director_fields_smooth patch.2.1 patch.2.2.1).1) sx
  have sn : ContDiffAt ℝ ∞ N base := (ContDiffAt.inv (f:=G) sg pos.ne').smul smg
  obtain ⟨Z,C,a,b,k,zz,nk,_,cyl⟩:=cylinder_of_constant_forms (sx.of_le (by decide)) (sn.of_le (by decide)) pos rank active fix
  have back : X.symm z=base:=by simpa only [mark] using X.left_inv hb
  have inv : Tendsto X.symm (𝓝 z) (𝓝 base):=back ▸ si.continuousAt.tendsto
  refine ⟨Z,C,k,zz,nk,?_⟩
  filter_upwards [inv.eventually cyl,inv.eventually rigid,X.open_target.mem_nhds (mark ▸ X.map_source hb)] with x h l hx
  intro v
  have label : (X.symm x) 2=base 2:=by change _=u z;simpa only [X.right_inv hx,←v] using l.1.symm
  obtain ⟨ort,_,all⟩:=h label
  refine ⟨by simpa only [N,X.right_inv hx] using ort,-b*((X.symm x) 0-base 0)+G base*a*((X.symm x) 1-base 1),?_⟩
  simpa only [N,X.right_inv hx,zero_smul,add_zero,zero_sub] using all 0

/-- One Cartesian axis serves all nearby physical invariant levels in the
regular repeated-normal branch. The radius on the level through x is the
absolute value of the displayed signed offset. -/
theorem physical_coaxial_levels {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (k : ℝ) (R : ℝ → ℝ),dot Z Z=1 ∧ k≠0 ∧ R (u z)=0 ∧ ContDiffAt ℝ ∞ R (u z) ∧
      ∀ᶠ x in 𝓝 z,dot Z (increasingLevelNormal u x)=0 ∧ dot (increasingLevelNormal u x) (increasingLevelNormal u x)=1 ∧
        R (u x)-k⁻¹≠0 ∧ ∃ t : ℝ,x=C+t • Z+(R (u x)-k⁻¹) • increasingLevelNormal u x := by
  obtain ⟨Z,C,k,zz,nk,cyl⟩:=physical_marked_cylinder patch
  obtain ⟨R,base,sR,fz,cf,field,offset⟩:=physical_base_level_offsets patch
  let d:=R ∘ u
  let n:=invariantGradient d
  let foot:=fun x=>x-d x • n x
  have lim : Tendsto foot (𝓝 z) (𝓝 z):=by
    have cfoot : ContinuousAt foot z:=cf
    simpa only [show foot z=z from fz] using cfoot.tendsto
  have sd : ContDiffAt ℝ ∞ d z:=sR.comp z patch.2.1
  have rad : ∀ᶠ x in 𝓝 z,d x-k⁻¹≠0 := (sd.continuousAt.sub continuousAt_const).eventually_ne
    (by change R (u z)-k⁻¹≠0;rw [base,zero_sub];exact neg_ne_zero.mpr (inv_ne_zero nk))
  refine ⟨Z,C,k,R,zz,nk,base,sR,?_⟩
  filter_upwards [offset,lim.eventually cyl,rad,field,lim.eventually field] with x data leaf good mx mf
  obtain ⟨label,normal,unit,returnx⟩:=data
  obtain ⟨per,t,line⟩:=leaf label
  have matchx : increasingLevelNormal u x=n x := mx.symm
  have matchfoot : increasingLevelNormal u (foot x)=n (foot x) := mf.symm
  change n (foot x)=n x at normal
  change x=foot x+d x • n (foot x) at returnx
  rw [matchfoot,normal] at per line
  refine ⟨matchx.symm ▸ per,matchx.symm ▸ unit,good,t,?_⟩
  calc
    x=foot x+d x • n x := by simpa only [normal] using returnx
    _=C+t • Z+(R (u x)-k⁻¹) • increasingLevelNormal u x := by rw [line,matchx,sub_smul];simp only [d,Function.comp_apply,neg_smul];abel
end
end Ericksen.Variable
