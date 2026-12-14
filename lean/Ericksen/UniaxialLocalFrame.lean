import Ericksen.RepeatedPlaneNormal
import Ericksen.PhysicalCyclicCoframe
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Compatibility Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

private theorem cross_regular {f g : V → V} {x : V} (hf : ContDiffAt ℝ 3 f x)
    (hg : ContDiffAt ℝ 3 g x) : ContDiffAt ℝ 3 (fun y=>crossProduct (f y) (g y)) x := by
  have F:=contDiffAt_pi.mp hf
  have G:=contDiffAt_pi.mp hg
  apply contDiffAt_pi.mpr
  intro i;fin_cases i <;> exact ((F _).mul (G _)).sub ((F _).mul (G _))

/-- A C³ unit director admits a local orthonormal moving frame with that
director as its last vector. No choice of the repeated eigendirections is required. -/
theorem director_frame_germ {n : V → V} {x : V} (sm : ContDiffAt ℝ 3 n x)
    (unit : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1) :
    ∃ e : Fin 3 → V → V,e 2=n ∧
      (∀ i,ContDiffAt ℝ 3 (e i) x) ∧ ∀ᶠ y in 𝓝 x,gram (fun i=>e i y) (fun _=>1) := by
  obtain ⟨a,aa,an,_⟩:=common_unit_normal (n x) 0
  let b:=fun y=>crossProduct (n y) a
  let s:=fun y=>dotProduct (b y) (b y)
  let U:=fun y=>(Real.sqrt (s y))⁻¹ • b y
  let W:=fun y=>crossProduct (n y) (U y)
  have bn : s x=1 := by
    change dotProduct (crossProduct (n x) a) (crossProduct (n x) a)=1
    rw [cross_dot_cross,show dotProduct (n x) (n x)=1 from unit.self_of_nhds,
      show dotProduct a a=1 from aa,show dotProduct a (n x)=0 from an];ring
  have bs : ContDiffAt ℝ 3 b x := cross_regular sm contDiffAt_const
  have ss : ContDiffAt ℝ 3 s x := ContDiffAt.sum fun i _=>(contDiffAt_pi.mp bs i).mul (contDiffAt_pi.mp bs i)
  have pos : 0<s x := by rw [bn];norm_num
  have us : ContDiffAt ℝ 3 U x := ((ss.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne').smul bs
  have ws : ContDiffAt ℝ 3 W x := cross_regular sm us
  refine ⟨![U,W,n],rfl,?_,?_⟩
  · intro i;fin_cases i
    exact us
    exact ws
    exact sm
  filter_upwards [unit,ss.continuousAt.eventually (lt_mem_nhds pos)] with y nn hy
  have uu : dotProduct (U y) (U y)=1 := by
    change dotProduct (_ • b y) (_ • b y)=1
    rw [smul_dotProduct,dotProduct_smul]
    change (Real.sqrt (s y))⁻¹*((Real.sqrt (s y))⁻¹*s y)=1
    field_simp [(Real.sqrt_pos.mpr hy).ne']
  have nu : dotProduct (n y) (U y)=0 := by
    change dotProduct (n y) (_ • crossProduct (n y) a)=0
    rw [dotProduct_smul,dot_self_cross,smul_zero]
  have nw : dotProduct (n y) (W y)=0 := dot_self_cross ..
  have uw : dotProduct (U y) (W y)=0 := dot_cross_self ..
  have ww : dotProduct (W y) (W y)=1 := by
    rw [show W y=crossProduct (n y) (U y) from rfl,cross_dot_cross,uu,nu,show dotProduct (n y) (n y)=1 from nn];ring
  intro i j
  change dotProduct ((![U,W,n] : Fin 3 → V → V) i y) ((![U,W,n] : Fin 3 → V → V) j y)=_
  fin_cases i <;> fin_cases j <;> simp [uu,ww,show dotProduct (n y) (n y)=1 from nn,nu,nw,uw,
    dotProduct_comm (U y) (n y),dotProduct_comm (W y) (n y),dotProduct_comm (W y) (U y)]

/-- The nine measured bracket functions retain two derivatives in a C³
frame. These are the actual bracket measurements of Appendix G. -/
theorem measured_brackets_C2 {e : Fin 3 → V → V} {z : V} (se : ∀ i,ContDiffAt ℝ 3 (e i) z) (s : Fin 9) :
    ContDiffAt ℝ 2 (fun y=>measured e (fun _=>1) y s) z := by
  have b (i j : Fin 3) : ContDiffAt ℝ 2 (bracket (e i) (e j)) z :=
    (((se j).fderiv_right (m:=2) (by norm_num)).clm_apply ((se i).of_le (by decide))).sub
      (((se i).fderiv_right (m:=2) (by norm_num)).clm_apply ((se j).of_le (by decide)))
  dsimp only [measured,dot]
  apply ContDiffAt.div_const;apply ContDiffAt.sum
  intro m _
  exact (contDiffAt_pi.mp (b _ _) m).mul ((contDiffAt_pi.mp (se _) m).of_le (by decide))
end
end Ericksen.Repeated
