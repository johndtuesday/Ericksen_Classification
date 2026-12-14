import Ericksen.SphereFootEnergy
import Ericksen.ProperOrbitEnergyBounds
import Ericksen.SectionEnergyShares
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- A positive weighted principal section with uniform ordered speed ratios
has a uniformly Euclidean spherical pullback metric. The estimates are
global and independent of position, log radius, and proximity to either pole. -/
theorem uniform_proper_sphere_metric (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (g : Generator (-1)) (q : V) (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (ratios : ∃ ε : ℝ,0<ε ∧ ∀ p i j,ε≤(S p).2 i/(S p).2 j ∧ (S p).2 i/(S p).2 j≤ε⁻¹)
    (an : ∀ z,AnalyticAt ℝ G z) (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 1 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (q0 : (outwardGenerator g).field q=0) :
    ∃ c C : ℝ,0<c ∧ ∀ p h : ℝ × ℝ,
      let u:=fderiv ℝ (properCoverQuotient G g q) p h
      c*(h.1^2+h.2^2)≤dot u u ∧ dot u u≤C*(h.1^2+h.2^2) := by
  obtain ⟨ε,he,ratio⟩:=ratios
  obtain ⟨δ,hd,share⟩:=uniform_section_energy_shares S w positive weights he (fun p i j=>(ratio p i j).1)
  let Y:=outwardGenerator g
  let k:=1+dot Y.spin Y.spin
  have hk : 0<k:=by dsimp only [k];linarith [cartesian_energy_nonneg Y.spin]
  refine ⟨δ/4,2*(1+k)*k,by positivity,?_⟩
  intro p h
  let z:=coverPlaneSlice p
  let x:=G z
  let D:=fderiv ℝ G z
  let U:=D (coverPlaneSlice h)
  let X:=D (basisVector 2)
  let b:=sectionEnergyWeights S w p
  let T:=∑ i,b i
  let n:=h.1^2+h.2^2
  let R:=dot (x-q) (x-q)
  let a:=fderiv ℝ (centeredLogRadius q) x U
  let u:=fderiv ℝ (properCoverQuotient G g q) p h
  have bn (i) : 0≤b i := mul_nonneg (weights i).le (sq_nonneg _)
  have bp (i) : 0<b i := mul_pos (weights i) (sq_pos_of_pos (positive p i))
  have tpos : 0<T:=Finset.sum_pos (fun i _=>bp i) Finset.univ_nonempty
  have hn : 0≤n:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have xx : dot X X=T:=(met z _ _).trans (section_vertical_energy S w p)
  have gen : Y.field x= -X := (outward_generator_field g x).trans (congrArg Neg.neg (vert z).symm)
  have away : x≠q := by
    intro e
    have zero : X=0:=neg_eq_zero.mp (gen.symm.trans (e ▸ q0))
    rw [zero] at xx
    simp [dot] at xx
    linarith
  have pr : 0<R:=lt_of_le_of_ne (cartesian_energy_nonneg _) (fun eq=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp eq.symm)))
  have yr:=proper_field_energy_bounds Y q x q0
  rw [gen] at yr
  have negnorm : dot (-X) (-X)=dot X X:=by change dotProduct (-X) (-X)=dotProduct X X;simp
  rw [negnorm,xx] at yr
  have rangeR : R≤T ∧ T≤k*R:=yr
  have dp:=(unit_orbit_foot_smooth Y q x away).differentiableAt (by decide : (1 : WithTop ℕ∞)≤2)
  have comp:=dp.hasFDerivAt.comp p ((an z).differentiableAt.hasFDerivAt.comp p (coverPlaneSlice.hasFDerivAt (x:=p)))
  have eq : u=fderiv ℝ (unitOrbitFoot Y q) x U:= (DFunLike.congr_fun comp.fderiv h)
  have energy : R*dot u u=dot (U-a • Y.field x) (U-a • Y.field x) :=by
    rw [eq];exact sphere_foot_energy Y q x q0 away U
  have shift (s : ℝ) : dot (U+s • X) (U+s • X)=b 0*(h.1+s)^2+b 1*(h.2+s)^2+b 2*s^2 := by
    have e:= (met z (coverPlaneSlice h+s • basisVector 2) _).trans (section_shift_energy S w p h s)
    change dot (D _) (D _)=_ at e
    simpa only [map_add,map_smul] using e
  have h0 := shift 0
  simp only [zero_smul,add_zero,zero_pow (by decide : 2≠0),mul_zero] at h0
  have upperU : dot U U≤T*n := by
    have left : b 0≤T := Finset.single_le_sum (fun i _=>bn i) (Finset.mem_univ 0)
    have right : b 1≤T := Finset.single_le_sum (fun i _=>bn i) (Finset.mem_univ 1)
    rw [h0,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right left (sq_nonneg _)) (mul_le_mul_of_nonneg_right right (sq_nonneg _))
  have low:=section_residual_lower b hd.le bn (share p) h a
  have E:=energy
  rw [gen,smul_neg,sub_neg_eq_add,shift] at E
  have bound:=orbit_residual_upper Y q x U q0 away
  change dot (U-a • Y.field x) (U-a • Y.field x)≤2*(1+k)*dot U U at bound
  change δ/4*n≤dot u u ∧ dot u u≤2*(1+k)*k*n
  constructor
  · apply le_of_mul_le_mul_left (a:=R) _ pr
    have ls:=mul_le_mul_of_nonneg_right rangeR.1 (mul_nonneg hd.le hn)
    change δ*T*n≤4*(b 0*(h.1+a)^2+b 1*(h.2+a)^2+b 2*a^2) at low
    rw [← E] at low
    linear_combination (1 / 4 : ℝ)*ls+(1 / 4 : ℝ)*low
  · apply le_of_mul_le_mul_left (a:=R) _ pr
    have h1:=mul_le_mul_of_nonneg_left upperU (show 0≤2*(1+k) by linarith)
    have h2:=mul_le_mul_of_nonneg_right rangeR.2 (show 0≤(2*(1+k))*n by positivity)
    linarith
end
end Ericksen.OneTwist
