import Ericksen.PhysicalCylinderPressureTests
import Ericksen.MovingGramSpin

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- In fixed Cartesian coordinates a unit angular displacement differentiates both
indices of the invariant material strain at the unit-radius mark. -/
def turningEntry (C : Mat) (i j : Fin 3) :=
  (![-C 1 j,C 0 j,0] : V) i+(![-C i 1,C i 0,0] : V) j

/-- The differential matching of two rotations gives the infinitesimal rotation
law for the full Cartesian material Gram, with two fixed input vectors. -/
theorem matched_gram_rate {d : V} (f : BasedFrame d) (s t : Generator 0)
    (push : forwardMatch f s t) (a b : V) :
    let x := f.chart.base.coords
    let F := placed f.chart
    let J := fderiv ℝ F x
    fderiv ℝ (fun y => dot (fderiv ℝ F y a) (fderiv ℝ F y b)) x (s.field x)=
      -(dot (J (s.rotation a)) (J b)+dot (J a) (J (s.rotation b))) := by
  intro x F J
  have reg : ContDiffAt ℝ 2 F x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  have dj := (reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have col (v : V) := dj.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have vel (v : V) : fderiv ℝ (fun y => fderiv ℝ F y v) x (s.field x)=
      t.rotation (J v)-J (s.rotation v) := by
    have law := matched_killing_jet reg s.data t.data (by simpa only [Generator.data_field] using push) v
    simp only [Generator.data_field] at law
    rw [reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v (s.field x)] at law
    rw [(col v).fderiv]
    change J 0+fderiv ℝ (fderiv ℝ F) x (s.field x) v=_
    rw [map_zero,zero_add,eq_sub_iff_add_eq]
    simpa only [s.rotation_eq_cross,t.rotation_eq_cross] using law
  have e := Tilt.dot_derivative (fun _ => s.field x) (fun y => fderiv ℝ F y a) (fun y => fderiv ℝ F y b)
    (col a).differentiableAt (col b).differentiableAt
  change fderiv ℝ _ x (s.field x)=dot (fderiv ℝ (fun y => fderiv ℝ F y a) x (s.field x)) (J b)+
    dot (J a) (fderiv ℝ (fun y => fderiv ℝ F y b) x (s.field x)) at e
  rw [e,vel,vel]
  change dotProduct _ _+dotProduct _ _=_
  rw [sub_dotProduct,dotProduct_sub]; change _= -(dotProduct _ _+dotProduct _ _)
  have sk := t.skew (J a) (J b)
  change dotProduct _ _+dotProduct _ _=0 at sk
  linarith

/-- Normalized strain agrees as a full fixed-coordinate germ with the Gram in
the original marked ruler; its Cartesian derivatives can be taken on either side. -/
theorem normalized_source_gram {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0)
    (D : Mat) (i j : Fin 3) :
    (fun z => placementStrain (cartesianPlacement f r D) z i j) =ᶠ[𝓝 (0:V)]
      (fun z => sourceGram f D (rulerPoint f.chart.base.coords r D z) i j) := by
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  filter_upwards [near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with z h
  have df : DifferentiableAt ℝ (placed f.chart) (rulerPoint f.chart.base.coords r D z) :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds h)).differentiableAt (by simp)
  simp only [placementStrain,normalized_placement_column f D hr z df,sourceGram]; rfl

/-- The measured first Cartesian tensor jet satisfies the angular rotation law
at every physical mark of the fixed-data pure-rotation locus. -/
theorem actual_turning_entry {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (i j : Fin 3) :
    (readCartesianState d G x).1.1.2 1 i j=turningEntry (cylindricalMatrix d G x) i j := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,sp,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let D : Mat := physicalDirections f s r
  let C := placementStrain (cartesianPlacement f r D)
  let X := rulerPoint f.chart.base.coords r D
  let T := fun y => sourceGram f D y i j
  let J := fderiv ℝ (placed f.chart) f.chart.base.coords
  let ω := Real.sqrt (dot s.spin s.spin)
  have nw : ω≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (s.spin a))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm)))).ne'
  have df := ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have reg (v : V) : DifferentiableAt ℝ (fun y => fderiv ℝ (placed f.chart) y v) f.chart.base.coords :=
    df.clm_apply (differentiableAt_const _)
  have dT : DifferentiableAt ℝ T (X 0) := by
    rw [show X 0=f.chart.base.coords from ruler_point_zero ..]
    exact DifferentiableAt.sum (u:=Finset.univ) fun a _ => (differentiableAt_pi.mp (reg (D i)) a).mul (differentiableAt_pi.mp (reg (D j)) a)
  let π := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V)
  have eq : π ∘ C =ᶠ[𝓝 (0:V)] T ∘ X := normalized_source_gram f hr.ne' D i j
  have dc := (normalized_gram_smooth f hr.ne' D).self_of_nhds.differentiableAt (by simp)
  have der := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (basisVector 1)
  have inner := ruler_point_derivative f.chart.base.coords r D 0
  rw [fderiv_comp _ π.differentiableAt dc,π.fderiv,fderiv_comp (f:=X) (g:=T) _ dT inner.differentiableAt,inner.fderiv] at der
  have vec : Cartesian.linear D.transpose (basisVector 1)=D 1 := by ext n; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,vec] at der
  change fderiv ℝ C 0 (basisVector 1) i j=fderiv ℝ T (X 0) (r • D 1) at der
  rw [show X 0=f.chart.base.coords from ruler_point_zero ..] at der
  have arm := spin_times_angular f s hr.ne' ss
  have v : ω • (r • D 1)=s.field f.chart.base.coords := by rw [smul_smul]; exact arm
  have eqω := congrArg (ω* ·) der
  change ω*(fderiv ℝ C 0 (basisVector 1) i j)=ω*fderiv ℝ T f.chart.base.coords (r • D 1) at eqω
  rw [show ω * fderiv ℝ T f.chart.base.coords (r • D 1) = fderiv ℝ T f.chart.base.coords (ω • (r • D 1)) by exact (map_smul (fderiv ℝ T f.chart.base.coords) ω (r • D 1)).symm,v] at eqω
  change ω • _=fderiv ℝ (fun y => dot (fderiv ℝ (placed f.chart) y (D i)) (fderiv ℝ (placed f.chart) y (D j))) _ _ at eqω
  rw [matched_gram_rate f s t push] at eqω
  let M := cylindricalMatrix d (dot s.spin s.spin) (normMark f t r)
  have val (a b : Fin 3) : M a b=dot (J (D a)) (J (D b)) := physical_strain_reading f s t hr pos inj push a b
  obtain ⟨r0,r1,r2⟩ := ruler_rotation_columns f s hr.ne' ss sp
  change s.rotation (D 0)=ω • D 1 at r0
  change s.rotation (D 1)= -ω • D 0 at r1
  change s.rotation (D 2)=0 at r2
  have turn (a b : Fin 3) : -dot (J (s.rotation (D a))) (J (D b))=
      ω*(![-M 1 b,M 0 b,0] : V) a := by
    fin_cases a
    · change -dot (J (s.rotation (D 0))) (J (D b))=ω*(-M 1 b)
      rw [r0,map_smul,val]; change -((ω • J (D 1)) ⬝ᵥ J (D b))=_
      rw [smul_dotProduct]; change -(ω*_)=ω*(-_); unfold dot dotProduct; ring
    · change -dot (J (s.rotation (D 1))) (J (D b))=ω*M 0 b
      rw [r1,map_smul,val]; change -((-ω • J (D 0)) ⬝ᵥ J (D b))=_
      rw [smul_dotProduct]; change -(-ω*_)=ω*_; unfold dot dotProduct; ring
    · change -dot (J (s.rotation (D 2))) (J (D b))=ω*0
      rw [r2,map_zero]; simp [dot]
  rw [physical_cartesian_reading f s t hr ss sp pos inj push rad]
  change fderiv ℝ C 0 (basisVector 1) i j=turningEntry M i j
  apply mul_left_cancel₀ (a:=ω) nw
  change ω*(fderiv ℝ C 0 (basisVector 1) i j)=_ at eqω
  rw [eqω,neg_add,turn,show dot (J (D i)) (J (s.rotation (D j)))=dot (J (s.rotation (D j))) (J (D i)) from dotProduct_comm ..,turn]
  have symm (a b : Fin 3) : M a b=M b a := by rw [val,val]; exact dotProduct_comm .. 
  unfold turningEntry; rw [symm 1 i,symm 0 i]; ring

end
end Ericksen.Plane.CylinderModes
