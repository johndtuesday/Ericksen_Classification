import Ericksen.PhysicalQuotientCoverage
import Ericksen.ProperZoomVelocities
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.NormedSpace.Connected

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- A full punctured forward development with local physical equations.
No inverse, injectivity, surjectivity or extension at the center is assumed. -/
def puncturedLocalPlacement (F : V→V) (Y D : Generator 1) (q : V) : Prop :=
  ∀ x,x≠q → ContDiffAt ℝ 2 F x ∧ (chartJac F x).det=1 ∧ fderiv ℝ F x (Y.field x)=D.field (F x)

/-- Noncentral input cannot map to the target center. The local unit
Jacobian and the injectivity of the centered similarity increment suffice. -/
theorem local_placement_misses_center (F : V→V) (Y D : Generator 1) (q p : V) (cy : Y.field q=0) (cd : D.field p=0)
    (data : puncturedLocalPlacement F Y D q) : puncturedMatched F Y D q p := by
  intro x nx
  obtain ⟨reg,vol,law⟩:=data x nx
  refine ⟨?_,reg,law⟩
  intro eq
  have df:=reg.differentiableAt (by decide)
  have unit : (jac F x).det=1:=chartJac_eq df ▸ vol
  have inj:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (jac F x)).mpr (unit.symm ▸ isUnit_one))
  rw [eq,cd,←mat_action] at law
  have v:=inj (law.trans (mulVec_zero _).symm)
  rw [proper_center_increment Y q x cy] at v
  have a:=proper_increment_injective Y (v.trans (map_zero _).symm)
  exact nx (sub_eq_zero.mp a)

/-- The physical forward map restricted to the punctured spaces. -/
def puncturedSpaceMap (F : V→V) (q p : V) (avoids : ∀ x,x≠q → F x≠p) :
    {x : V // x≠q} → {y : V // y≠p} := fun x=>⟨F x.1,avoids x.1 x.2⟩

/-- For any parameter and any time the physical output log radius is the
elapsed time plus the output log radius on the source unit section. -/
theorem punctured_log_time (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c t : ℝ) (a : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (rf : puncturedMatched F Y D q p) :
    centeredLogRadius p (F (spinShellChart q U g ![t,a.1,a.2]))=t+inverseRadiusProfile F p q U a := by
  rw [punctured_spin_development F D Y p q T U c g t a cd cy ot dt ou du sc sg rf,(spin_chart_radius p T c ot _).2];rfl

/-- The physical matched map is proper between the two punctured spaces.
A candidate preimage of y has its source time determined continuously by
y and one label in the compact closed angular rectangle. -/
theorem punctured_development_proper (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (rf : puncturedMatched F Y D q p) :
    IsProperMap (puncturedSpaceMap F q p fun x nx=>(rf x nx).1) := by
  let f:=puncturedSpaceMap F q p fun x nx=>(rf x nx).1
  have cf : Continuous f:=by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x=>(rf x.1 x.2).2.1.continuousAt.comp continuous_subtype_val.continuousAt
  have logC : Continuous (fun y : {y : V // y≠p}=>centeredLogRadius p y.1):=continuous_iff_continuousAt.mpr fun y=>(centered_log_radius_smooth p _ y.2).continuousAt.comp continuous_subtype_val.continuousAt
  have ell : Continuous (inverseRadiusProfile F p q U):=by
    apply continuous_iff_continuousAt.mpr;intro a
    have pt:=rf _ (unit_mark_noncentral q U ou a)
    exact ((centered_log_radius_smooth p _ pt.1).continuousAt.comp pt.2.1.continuousAt).comp (regular_shell_mark_smooth q U).continuous.continuousAt
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cf,?_⟩
  intro K hk
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp hk
  letI : CompactSpace sphereWorkDomain:=isCompact_iff_compactSpace.mp isCompact_Icc
  let A:=K × sphereWorkDomain
  let y:=fun z : A=>z.1.val;let b:=fun z : A=>z.2.val
  let t:=fun z : A=>centeredLogRadius p (y z).val-inverseRadiusProfile F p q U (b z)
  have cb : Continuous b:=continuous_subtype_val.comp continuous_snd
  have ct : Continuous t:=(logC.comp (continuous_subtype_val.comp continuous_fst)).sub (ell.comp cb)
  let v:=fun z : A=>(![t z,(b z).1,(b z).2] : V)
  have cv : Continuous v:=continuous_pi fun i=>by fin_cases i;exact ct;exact cb.fst;exact cb.snd
  let w:=fun z : A=>(⟨spinShellChart q U g (v z),spin_chart_noncentral q U g ou _⟩ : {x : V // x≠q})
  have cw : Continuous w:=((spin_chart_smooth q U g).continuous.comp cv).subtype_mk _
  apply (isCompact_range cw).of_isClosed_subset (hk.isClosed.preimage cf)
  intro x hx
  obtain ⟨a,ha,rep⟩:=spin_chart_closed_cover q x.val U g ou x.property
  let z : A:=(⟨f x,hx⟩,⟨a,ha⟩)
  refine ⟨z,Subtype.ext ?_⟩
  have time:=punctured_log_time F Y D q p U T g c (centeredLogRadius q x.val) a cy cd ou du ot dt sg sc rf
  rw [rep] at time
  change spinShellChart q U g ![centeredLogRadius p (F x.val)-inverseRadiusProfile F p q U a,a.1,a.2]=x.val
  rwa [show centeredLogRadius p (F x.val)-inverseRadiusProfile F p q U a=centeredLogRadius q x.val by linarith]

/-- The range of the punctured physical placement is open, since the
forward differential is invertible at every source point. -/
theorem punctured_development_open_range (F : V→V) (Y D : Generator 1) (q p : V) (data : puncturedLocalPlacement F Y D q)
    (avoid : ∀ x,x≠q → F x≠p) : IsOpen (range (puncturedSpaceMap F q p avoid)) := by
  apply isOpen_iff_mem_nhds.mpr; rintro y ⟨x,rfl⟩
  obtain ⟨reg,vol,_⟩:=data x.val x.property
  have unit : (jac F x.val).det=1:=chartJac_eq (reg.differentiableAt (by decide)) ▸ vol
  obtain ⟨e,eq,mem,sm⟩:=regular_parameters reg (unit.trans_ne one_ne_zero)
  have tgt : F x.val∈e.target:=eq ▸ e.map_source mem
  have base : e.symm (F x.val)=x.val:=by rw [←eq];exact e.left_inv mem
  have near : ∀ᶠ y in 𝓝 (F x.val), e.symm y≠q:=sm.continuousAt (eventually_ne_nhds (show e.symm (F x.val)≠q by rw [base];exact x.property))
  let fx:=puncturedSpaceMap F q p avoid x
  have tend : Tendsto (Subtype.val : {v : V // v≠p} → V) (𝓝 fx) (𝓝 (F x.val)):=continuous_subtype_val.continuousAt.tendsto
  filter_upwards [tend.eventually (e.open_target.mem_nhds tgt),tend.eventually near] with y hy hn
  exact ⟨⟨e.symm y.val,hn⟩,Subtype.ext (eq ▸ e.right_inv hy)⟩

/-- A global punctured placement satisfying only the local physical laws
is onto the punctured target: its range is nonempty, open and closed
in connected Cartesian three-space with the center removed. -/
theorem punctured_development_onto (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) : SurjOn F {x | x≠q} {y | y≠p} := by
  have rf:=local_placement_misses_center F Y D q p cy cd data
  let f:=puncturedSpaceMap F q p fun x nx=>(rf x nx).1
  have proper:=punctured_development_proper F Y D q p U T g c cy cd ou du ot dt sg sc rf
  have op:=punctured_development_open_range F Y D q p data (fun x nx=>(rf x nx).1)
  have cl : IsClosed (range f):=by simpa using proper.isClosedMap _ isClosed_univ
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have hconn : IsPreconnected {y : V | y≠p}:=(isConnected_compl_singleton_of_one_lt_rank rank p).isPreconnected
  letI : PreconnectedSpace {y : V // y≠p}:=isPreconnected_iff_preconnectedSpace.mp hconn
  let a : {x : V // x≠q}:=⟨regularShellMark q U (0,0),unit_mark_noncentral q U ou _⟩
  have all : range f=univ:=IsClopen.eq_univ ⟨cl,op⟩ ⟨f a,a,rfl⟩
  intro y hy
  obtain ⟨x,hx⟩:=range_eq_univ.mp all ⟨y,hy⟩
  exact ⟨x.val,x.property,congrArg Subtype.val hx⟩

end
end Ericksen.Plane.Dilation
