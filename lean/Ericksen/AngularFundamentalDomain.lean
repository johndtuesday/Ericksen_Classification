import Ericksen.InverseSectionCoordinates
import Mathlib.Algebra.Order.ToIntervalMod

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Angular labels strictly between the two poles and the two longitude edges. -/
def openAngularRectangle : Set (ℝ×ℝ) := Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi)

/-- The open angular rectangle is open and is contained in the closed integration rectangle. -/
theorem angular_rectangle_open : IsOpen openAngularRectangle ∧ openAngularRectangle⊆sphereWorkDomain :=
  ⟨isOpen_Ioo.prod isOpen_Ioo,fun _ h=>⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩⟩

/-- At a common physical point the two spin-chart times agree. An interior
angular label is unique even when compared with a closed-rectangle label. -/
theorem spin_chart_unique_label (q : V) (U : Mat) (g s t : ℝ) (a b : ℝ×ℝ)
    (ou : U.transpose*U=1) (ha : a∈openAngularRectangle) (hb : b∈sphereWorkDomain)
    (same : spinShellChart q U g ![s,a.1,a.2]=spinShellChart q U g ![t,b.1,b.2]) : s=t ∧ a=b := by
  have eq:=congrArg (centeredLogRadius q) same
  rw [(spin_chart_radius q U g ou _).2,(spin_chart_radius q U g ou _).2] at eq
  change s=t at eq;subst t
  rw [spin_shell_position,spin_shell_position] at same
  have img:=smul_right_injective V (Real.exp_ne_zero s) (add_left_cancel same)
  have vec:=congrArg U.transpose.mulVec img
  simp only [mulVec_mulVec,ou,one_mulVec] at vec
  have height : Real.cos a.1=Real.cos b.1:=congrFun vec 2
  have lat:=Real.injOn_cos (show a.1∈Icc 0 Real.pi from ⟨ha.1.1.le,ha.1.2.le⟩) (show b.1∈Icc 0 Real.pi from ⟨hb.1.1,hb.2.1⟩) height
  have co : Real.sin a.1*Real.cos (a.2+g*s)=Real.sin b.1*Real.cos (b.2+g*s):=congrFun vec 0
  have si : Real.sin a.1*Real.sin (a.2+g*s)=Real.sin b.1*Real.sin (b.2+g*s):=congrFun vec 1
  rw [←lat] at co si
  have nz:=(Real.sin_pos_of_pos_of_lt_pi ha.1.1 ha.1.2).ne'
  have diff : Real.cos (a.2-b.2)=1:=by
    rw [show a.2-b.2=(a.2+g*s)-(b.2+g*s) by ring,Real.cos_sub,mul_left_cancel₀ nz co,mul_left_cancel₀ nz si]
    nlinarith only [Real.sin_sq_add_cos_sq (b.2+g*s)]
  have b0 : 0≤b.2:=hb.1.2
  have b1 : b.2≤2*Real.pi:=hb.2.2
  have longitude:= (Real.cos_eq_one_iff_of_lt_of_lt (show -(2*Real.pi)<a.2-b.2 by linarith only [ha.2.1,b1])
    (show a.2-b.2<2*Real.pi by linarith only [ha.2.2,b0])).mp diff
  exact ⟨rfl,Prod.ext lat (sub_eq_zero.mp longitude)⟩

/-- Every noncentral physical point has at least one closed-rectangle
representative, including on the rotation axis and longitude seam. -/
theorem spin_chart_closed_cover (q x : V) (U : Mat) (g : ℝ) (ou : U.transpose*U=1) (away : x≠q) :
    ∃ z∈sphereWorkDomain,spinShellChart q U g ![centeredLogRadius q x,z.1,z.2]=x := by
  let y:=U.transpose.mulVec (x-q)
  have back : U.mulVec y=x-q:=by simp only [y,mulVec_mulVec,mul_eq_one_comm.mp ou,one_mulVec]
  have raw : ∃ (t θ φ : ℝ),θ∈Icc 0 Real.pi ∧ spinShellChart q U g ![t,θ,φ]=x:=by
    by_cases off : 0<(y 0)^2+(y 1)^2
    · obtain ⟨v,h,e⟩:=spin_chart_off_axis q x U g ou off
      exact ⟨v 0,v 1,v 2,⟨h.1.le,h.2.le⟩,e⟩
    · have a : y 0=0:=by nlinarith [sq_nonneg (y 1)]
      have b : y 1=0:=by nlinarith [sq_nonneg (y 0)]
      have nz : y 2≠0:=by
        intro zero
        have v : y=0:=by ext i;fin_cases i <;> first | exact a | exact b | exact zero
        rw [v,mulVec_zero] at back;exact away (sub_eq_zero.mp back.symm)
      have axis (t θ : ℝ) (hθ : Real.sin θ=0) (hv : Real.exp t*Real.cos θ=y 2) :
          spinShellChart q U g ![t,θ,0]=x:=by
        have h : cyl (Real.exp t*Real.sin θ) (0+g*t) (Real.exp t*Real.cos θ)=y:=by
          ext i;fin_cases i <;> simp [cyl,hθ,hv,a,b]
        change q+U.mulVec (cyl (Real.exp t*Real.sin θ) (0+g*t) (Real.exp t*Real.cos θ))=x
        rw [h,back];abel
      rcases lt_or_gt_of_ne nz with neg|pos
      · exact ⟨Real.log (-y 2),Real.pi,0,⟨Real.pi_pos.le,le_rfl⟩,axis _ _ Real.sin_pi (by rw [Real.exp_log (neg_pos.mpr neg),Real.cos_pi];ring)⟩
      · exact ⟨Real.log (y 2),0,0,⟨le_rfl,Real.pi_pos.le⟩,axis _ _ Real.sin_zero (by rw [Real.exp_log pos,Real.cos_zero,mul_one])⟩
  obtain ⟨t,θ,φ,hθ,rep⟩:=raw
  have per : Function.Periodic (fun a : ℝ=>spinShellChart q U g ![t,θ,a]) (2*Real.pi):=by
    intro a;simp [spinShellChart,cyl,show a+2*Real.pi+g*t=(a+g*t)+2*Real.pi by ring]
  let pos : 0<2*Real.pi:=by positivity
  let f:=toIcoMod pos 0 φ
  have hf:=toIcoMod_mem_Ico' pos φ
  have keep : spinShellChart q U g ![t,θ,f]=x:=(per.sub_zsmul_eq (x:=φ) (toIcoDiv pos 0 φ)).trans rep
  have time:= (spin_chart_radius q U g ou ![t,θ,f]).2
  rw [keep] at time
  exact ⟨(θ,f),⟨⟨hθ.1,hf.1⟩,⟨hθ.2,hf.2.le⟩⟩,time.symm ▸ keep⟩

/-- A fixed representative on the closed integration rectangle, selected
for each physical point away from the center. Interior representatives
are unique, so the selection at the cut does not affect their values. -/
def physicalOrbitLabel (q : V) (U : Mat) (g : ℝ) (x : V) : ℝ×ℝ := by
  classical
  exact if h : ∃ z∈sphereWorkDomain,spinShellChart q U g ![centeredLogRadius q x,z.1,z.2]=x then h.choose else (0,0)

/-- The selected label actually represents the point at its measured log radius. -/
theorem orbit_label_represents (q x : V) (U : Mat) (g : ℝ) (ou : U.transpose*U=1) (away : x≠q) :
    let z:=physicalOrbitLabel q U g x
    z∈sphereWorkDomain ∧ spinShellChart q U g ![centeredLogRadius q x,z.1,z.2]=x := by
  intro z;have h:=spin_chart_closed_cover q x U g ou away
  simpa [z,physicalOrbitLabel,dif_pos h] using h.choose_spec

/-- Every spin-chart mark misses its center, even at the poles. -/
theorem spin_chart_noncentral (q : V) (U : Mat) (g : ℝ) (ou : U.transpose*U=1) (v : V) : spinShellChart q U g v≠q := by
  intro eq;have e:=(spin_chart_radius q U g ou v).1
  rw [eq] at e;simp [coneRadius,dot] at e;exact (Real.exp_pos _).ne e

/-- The selected physical orbit label recovers an interior angular label
at every real log radius. -/
theorem orbit_label_on_chart (q : V) (U : Mat) (g t : ℝ) (ou : U.transpose*U=1) (z : ℝ×ℝ) (hz : z∈openAngularRectangle) :
    physicalOrbitLabel q U g (spinShellChart q U g ![t,z.1,z.2])=z := by
  obtain ⟨closed,rep⟩:=orbit_label_represents q _ U g ou (spin_chart_noncentral q U g ou _)
  exact (spin_chart_unique_label q U g _ _ z _ ou hz closed rep.symm).2.symm

end
end Ericksen.Plane.Dilation
