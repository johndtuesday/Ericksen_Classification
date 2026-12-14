import Ericksen.HorizontalLineReadings
import Ericksen.LeafPolynomialRigidity
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- On a fixed leaf line with a frozen first shear, the drift comparison
makes the squared second length affine in the second shift. Gauss forces
both log lengths to have zero i-derivative at each mark of nonzero time
drift. The two cross shifts and the first time drift are nonzero at the mark. -/
theorem frozen_weight_line {a b S T : V → ℝ} {i j : Fin 3} {z : V} {d₁ d₂ d₃ : ℝ}
    (d1 : d₁≠0) (d31 : d₃≠d₁)
    (sa : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y) (sb : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ b y)
    (ss : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ S y) (st : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ T y)
    (s0 : pd i S =ᶠ[𝓝 z] fun _=>0) (t0 : pd j T =ᶠ[𝓝 z] fun _=>0)
    (p : pd j S z≠0) (q : pd i T z≠0)
    (law : ∀ᶠ y in 𝓝 z,directionalShearLaws i j a b S T d₁ d₂ d₃ y)
    (freeze : pd i (crossWeight a S j) =ᶠ[𝓝 z] fun _=>0)
    (time : pd 0 (crossWeight a S j) z≠0) : pd i a z=0 ∧ pd i b z=0 := by
  let f:=crossWeight a S j
  let g:=crossWeight b T i
  let ray:=fixedLeafLine z i
  let L:=fun t=>Real.exp (b (ray t))
  let A:=Real.exp (a z)
  have an : A≠0:=Real.exp_ne_zero _
  have nf : f z≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) p
  have ng : g z≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) q
  have fs:=sa.and ss |>.mono (fun y h=>cross_weight_smooth j h.1 h.2)
  have gs:=sb.and st |>.mono (fun y h=>cross_weight_smooth i h.1 h.2)
  have nozero := fs.self_of_nhds.continuousAt.eventually_ne nf
  have ai : pd i a =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [freeze,shift_weight_partial j sa ss s0,nozero] with y e h nz
    exact (mul_eq_zero.mp (h.symm.trans e)).resolve_left (mul_ne_zero (by norm_num) nz)
  have gi : pd i g =ᶠ[𝓝 z] fun _=>0:=law.mono fun _ h=>h.2.1
  have fz:=fixed_reading_jet 0 fs freeze
  have gz:=fixed_reading_jet 0 gs gi
  have gj:= (fixed_reading_jet j gs gi).2
  have ar:=fixed_reading_jet j sa ai
  have ajj:=(fixed_reading_jet j (sa.mono fun _ s=>pd_smooth s j) (zero_partial_jet j sa ai)).2
  have sp:=(fixed_reading_jet j ss s0).2
  obtain ⟨pt,dr,_⟩:=fixed_leaf_line_calculus z i
  have lim : Tendsto ray (𝓝 0) (𝓝 z) := by simpa only [pt] using (dr 0).continuousAt.tendsto
  have brate:=shift_weight_partial i sb st t0
  have bj : ∀ᶠ t in 𝓝 0,pd j b (ray t)=pd j b z := by
    filter_upwards [lim.eventually brate,gj,gz.1] with t e h k
    change g (ray t)=g z at k
    change pd j g (ray t)=pd j g z at h
    change pd j g (ray t)=4*g (ray t)*pd j b (ray t) at e
    rw [k,h,brate.self_of_nhds] at e
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ng) e.symm
  let den:=(d₃-d₁)*pd 0 f z
  have dn : den≠0:=mul_ne_zero (sub_ne_zero.mpr d31) time
  let α:= -(d₃-d₂)*A^2*pd 0 g z/den
  let β:= (d₃-d₂)*A^2*pd j g z/den
  have affine : ∀ᶠ t in 𝓝 0,L t^2=α+β*(T ∘ ray) t := by
    filter_upwards [lim.eventually (law.and freeze),gz.2,gj,fz.2,ar.1] with t h gv jv fv av
    have e:=h.1.2.2.1
    change (d₃-d₂)*Real.exp (a (ray t))^2*(pd 0 g (ray t)-_ *pd i g (ray t)-_ *pd j g (ray t))+
      (d₃-d₁)*L t^2*(pd 0 f (ray t)-_ *pd i f (ray t)-_ *pd j f (ray t))=0 at e
    rw [h.1.2.1,h.2,h.1.1,show a (ray t)=a z from av,show pd 0 g (ray t)=_ from gv,
      show pd j g (ray t)=_ from jv,show pd 0 f (ray t)=_ from fv] at e
    dsimp only [α,β,Function.comp_apply]
    linear_combination (norm := (field_simp [dn]; dsimp [den,A];ring)) e/den
  let c:= -(d₃/d₁-1)/A^2
  let h:= -(d₃/d₂-1)*(pd j (pd j a) z+(pd j a z-pd j b z)*pd j a z)
  let m:= -(d₁-d₂)/4*(f z*pd j S z/d₂)
  let n:= (d₁-d₂)/4*(g z)^2/d₁
  have cn : c≠0:=div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (fun e=>d31 (by simpa using (div_eq_iff d1).mp e)))) (pow_ne_zero _ an)
  have jets:=fixed_length_interval_jet i sb
  have shift : ∀ᶠ t in 𝓝 0,pd i T (ray t)=g z/L t^4 := by
    filter_upwards [gz.1] with t e
    apply (eq_div_iff (pow_ne_zero _ (Real.exp_ne_zero _))).mpr
    simpa [g,crossWeight,L,ray,mul_comm] using e
  have isreg : ∀ᶠ t in 𝓝 0,DifferentiableAt ℝ L t ∧ 0<L t ∧ HasDerivAt (T ∘ ray) (g z/L t^4) t := by
    filter_upwards [jets,lim.eventually st,shift] with t jv s eq
    rw [←eq];exact ⟨jv.1,Real.exp_pos _,fixed_leaf_line_derivative z i (s.differentiableAt (by decide))⟩
  have gauss : ∀ᶠ t in 𝓝 0,c*deriv (deriv L) t/L t+h/L t^2=m+n/L t^4 := by
    filter_upwards [jets,lim.eventually (law.and ai),ar.1,ar.2,ajj,bj,gz.1,fz.1,sp,shift] with t jet lawt av ajv avv bv gv fv pv qv
    have eq:=lawt.1.2.2.2
    change (d₃/d₁-1)*(-(pd i (pd i b) (ray t)+(pd i b (ray t)-pd i a (ray t))*pd i b (ray t))/Real.exp (a (ray t))^2)+
      (d₃/d₂-1)*(-(pd j (pd j a) (ray t)+(pd j a (ray t)-pd j b (ray t))*pd j a (ray t))/L t^2)=
      -(d₁-d₂)/4*(f (ray t)*pd j S (ray t)/d₂-g (ray t)*pd i T (ray t)/d₁) at eq
    rw [lawt.2,show a (ray t)=_ from av,show pd j a (ray t)=_ from ajv,show pd j (pd j a) (ray t)=_ from avv,bv,
      show f (ray t)=_ from fv,show g (ray t)=_ from gv,show pd j S (ray t)=_ from pv,qv] at eq
    rw [show deriv (deriv L) t=_ from jet.2.2]
    dsimp only [c,h,m,n,A]
    have lnz : L t≠0:=Real.exp_ne_zero _
    linear_combination (norm := (field_simp [lnz];ring)) eq
  have out:=affine_shift_gauss_rigidity cn isreg affine gauss
  have vel:=jets.self_of_nhds.2.1
  change deriv L 0=L 0*pd i b (fixedLeafLine z i 0) at vel
  rw [out,pt] at vel
  exact ⟨ai.self_of_nhds,(mul_eq_zero.mp vel.symm).resolve_left (Real.exp_ne_zero _)⟩
end
end Ericksen.OneTwist
