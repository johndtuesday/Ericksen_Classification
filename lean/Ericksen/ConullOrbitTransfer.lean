import Ericksen.MeasuredOrbitLabels

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Reciprocal physical developments induce inverse angular labels at
every interior input, even when the intermediate label is on the cut.
The two measured log radii sum to zero. Only the return map needs the
differential matching law for this one direction. -/
theorem physical_orbit_return (F G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (smooth : puncturedMatched F Y D q p) (b : ℝ×ℝ) (hb : b∈openAngularRectangle)
    (away : G (regularShellMark p T b)≠q) (back : F (G (regularShellMark p T b))=regularShellMark p T b) :
    let a:=measuredOrbitMap G p q T U g b
    measuredOrbitMap F q p U T c a=b ∧ inverseRadiusProfile G q p T b+inverseRadiusProfile F p q U a=0 := by
  intro a
  let u:=inverseRadiusProfile G q p T b;let v:=inverseRadiusProfile F p q U a
  let n:=measuredOrbitMap F q p U T c a
  have actual:=punctured_spin_development F D Y p q T U c g u a cd cy ot dt ou du sc sg smooth
  change F (spinShellChart q U g ![u,a.1,a.2])=spinShellChart p T c ![u+v,n.1,n.2] at actual
  rw [(measured_section_value G p q T U g b ou away).2,back,←spin_shell_zero p T c b] at actual
  have hn:=(measured_section_value F q p U T c a ot (smooth _ (unit_mark_noncentral q U ou a)).1).1
  have pair:=spin_chart_unique_label p T c 0 (u+v) b n ot hb hn actual
  exact ⟨pair.2.symm,pair.1.symm⟩

/-- Open angular labels paired with open angular labels. -/
def pairedAngularDomain (M : ℝ×ℝ→ℝ×ℝ) := openAngularRectangle ∩ M ⁻¹' openAngularRectangle

/-- Paired labels form an open set if the map is continuous at every
input with interior output. Continuity across a jump at the cut is unnecessary. -/
theorem paired_angular_open (M : ℝ×ℝ→ℝ×ℝ) (ct : ∀ z,M z∈openAngularRectangle → ContinuousAt M z) : IsOpen (pairedAngularDomain M) := by
  apply isOpen_iff_mem_nhds.mpr;intro z hz
  exact inter_mem (angular_rectangle_open.1.mem_nhds hz.1) ((ct z hz.2) (angular_rectangle_open.1.mem_nhds hz.2))

/-- Removing poles and the longitude edges leaves a conull angular rectangle
for ordinary two-dimensional Lebesgue measure. -/
theorem open_angular_conull : openAngularRectangle =ᵐ[volume] sphereWorkDomain := by
  have e:=Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ:=volume) (a:=0) (b:=Real.pi)) (Ioo_ae_eq_Icc (μ:=volume) (a:=0) (b:=2*Real.pi))
  rwa [Icc_prod_Icc] at e

/-- The additional cut arising from the other ruler is null. It lies in
the return image of a null edge set restricted to points with interior
output. Differentiability there is enough for preservation of null sets. -/
theorem reciprocal_cut_conull (M N : ℝ×ℝ→ℝ×ℝ)
    (range : MapsTo M openAngularRectangle sphereWorkDomain)
    (back : LeftInvOn N M openAngularRectangle)
    (diff : ∀ z,N z∈openAngularRectangle → DifferentiableAt ℝ N z) :
    pairedAngularDomain M =ᵐ[volume] sphereWorkDomain := by
  let O:=openAngularRectangle;let C:=sphereWorkDomain
  let B:=(C\O) ∩ N ⁻¹' O
  have null : volume B=0:=measure_mono_null inter_subset_left (ae_eq_set.mp open_angular_conull).2
  have dn : DifferentiableOn ℝ N B:=fun z hz=>(diff z hz.2).differentiableWithinAt
  letI : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have imageNull:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure (ℝ×ℝ)) dn null
  have incl : O\pairedAngularDomain M⊆N '' B:=by
    intro z hz
    exact ⟨M z,⟨⟨range hz.1,fun h=>hz.2 ⟨hz.1,h⟩⟩,show N (M z)∈O by rw [back hz.1];exact hz.1⟩,back hz.1⟩
  apply EventuallyEq.trans _ open_angular_conull
  apply ae_eq_set.mpr
  exact ⟨by rw [diff_eq_empty.mpr (show pairedAngularDomain M⊆openAngularRectangle from inter_subset_left),measure_empty],measure_mono_null incl imageNull⟩

/-- On paired open domains reciprocal angular maps are one-to-one and
onto in both directions. The inverse relations are needed only for interior inputs. -/
theorem paired_angular_bijection (M N : ℝ×ℝ→ℝ×ℝ) (back : LeftInvOn N M openAngularRectangle)
    (forth : LeftInvOn M N openAngularRectangle) :
    BijOn M (pairedAngularDomain M) (pairedAngularDomain N) ∧ M '' pairedAngularDomain M=pairedAngularDomain N := by
  have maps : MapsTo M (pairedAngularDomain M) (pairedAngularDomain N):=by
    intro z hz;exact ⟨hz.2,show N (M z)∈openAngularRectangle by rw [back hz.1];exact hz.1⟩
  have surj : SurjOn M (pairedAngularDomain M) (pairedAngularDomain N):=by
    intro z hz;exact ⟨N z,⟨hz.2,show M (N z)∈openAngularRectangle by rw [forth hz.1];exact hz.1⟩,forth hz.1⟩
  have bij : BijOn M (pairedAngularDomain M) (pairedAngularDomain N):=⟨maps,back.injOn.mono inter_subset_left,surj⟩
  exact ⟨bij,bij.image_eq⟩

end
end Ericksen.Plane.Dilation
