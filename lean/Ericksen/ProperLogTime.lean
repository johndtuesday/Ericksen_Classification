import Ericksen.PhysicalProperZoom
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- The centered log-radius difference divided by the zoom scale, with its
linear translation-limit value at zero scale. The Cartesian vector p
is the marked displacement from the actual center. -/
def properLogTime (ε : ℝ) (p x : V) :=
  if ε=0 then dot p x/dot p p else Real.log (dot (p+ε • x) (p+ε • x)/dot p p)/(2*ε)

private theorem sq_nonzero {p : V} (hp : p≠0) : dot p p≠0 :=
  fun e=>hp (dotProduct_self_eq_zero.mp e)

/-- The squared-radius ratio factors exactly as one plus the zoom scale
times a polynomial in the position divided by the marked squared radius. -/
theorem proper_radius_ratio (ε : ℝ) (p x : V) (hp : p≠0) :
    dot (p+ε • x) (p+ε • x)/dot p p=1+ε*((2*dot p x+ε*dot x x)/dot p p) := by
  field_simp [sq_nonzero hp]
  simp [dot,Fin.sum_univ_three];ring

/-- The divided difference of the logarithm removes the apparent singularity,
including whenever the first radius increment vanishes. -/
theorem proper_log_time_factor (ε : ℝ) (p x : V) (hp : p≠0) :
    let b:=(2*dot p x+ε*dot x x)/dot p p
    properLogTime ε p x=(b/2)*dslope Real.log 1 (1+ε*b) := by
  dsimp only
  by_cases e : ε=0
  · subst ε;simp [properLogTime,Real.deriv_log];ring
  let b:=(2*dot p x+ε*dot x x)/dot p p
  have law:=sub_smul_dslope Real.log 1 (1+ε*b)
  simp only [add_sub_cancel_left,smul_eq_mul,Real.log_one,sub_zero] at law
  rw [properLogTime,if_neg e,proper_radius_ratio ε p x hp]
  change Real.log (1+ε*b)/(2*ε)=b/2*dslope Real.log 1 (1+ε*b)
  rw [←law];field_simp;ring

/-- Joint real analyticity in scale, moving center displacement and based
position at zero zoom. Only a noncentral marked position is required. -/
theorem proper_log_time_analytic (p x : V) (hp : p≠0) :
    AnalyticAt ℝ (fun w : ℝ × V × V=>properLogTime w.1 w.2.1 w.2.2) (0,p,x) := by
  let o : ℝ × V × V:=(0,p,x)
  let b:=fun w : ℝ × V × V=>(2*dot w.2.1 w.2.2+w.1*dot w.2.2 w.2.2)/dot w.2.1 w.2.1
  have aa : AnalyticAt ℝ b o:=by
    apply ContDiffAt.analyticAt
    have a : ContDiffAt ℝ ω (fun w : ℝ × V × V=>w.2.1) o:=contDiffAt_fst.comp o contDiffAt_snd
    have c : ContDiffAt ℝ ω (fun w : ℝ × V × V=>w.2.2) o:=contDiffAt_snd.comp o contDiffAt_snd
    have prod {f g : ℝ × V × V → V} (f' : ContDiffAt ℝ ω f o) (g' : ContDiffAt ℝ ω g o) :
        ContDiffAt ℝ ω (fun w=>dot (f w) (g w)) o:=
      ContDiffAt.sum fun i _=>(contDiffAt_pi.mp f' i).mul (contDiffAt_pi.mp g' i)
    exact ((contDiffAt_const.mul (prod a c)).add (contDiffAt_fst.mul (prod c c))).div (prod a a) (sq_nonzero hp)
  have ls : AnalyticAt ℝ (dslope Real.log 1) 1:=by
    obtain ⟨s,h⟩:=analyticAt_log (x:=1) (by norm_num)
    exact ⟨_,h.has_fpower_series_dslope_fslope⟩
  have aa' : AnalyticAt ℝ (fun w : ℝ × V × V=>1+w.1*b w) o:=analyticAt_const.add (analyticAt_fst.mul aa)
  have comp : AnalyticAt ℝ (fun w : ℝ × V × V=>dslope Real.log 1 (1+w.1*b w)) o:=by
    apply AnalyticAt.comp _ aa'
    simpa only [o,zero_mul,add_zero] using ls
  apply ((aa.div analyticAt_const (by norm_num : (2:ℝ)≠0)).mul comp).congr
  have near : ∀ᶠ w : ℝ × V × V in 𝓝 o,w.2.1≠0:=(continuous_fst.comp continuous_snd).continuousAt.eventually_ne hp
  filter_upwards [near] with w hw
  exact (proper_log_time_factor w.1 w.2.1 w.2.2 hw).symm

end
end Ericksen.Plane.Dilation
