import Ericksen.MeasuredPairEvolution
import Ericksen.HorizontalLapseHessian
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The intrinsic lapse Hessian for horizontal ruler weights c,k in
the physical shared chart. Its entries use the leaf connection. -/
def pairLapseHessian (u v : V → ℝ) (c k : ℝ) (z : V) (i j : Fin 2) : ℝ :=
  horizontalHessian (fun y=>c*Real.exp (2*(-u y-v y))) (fun y=>k*Real.exp (2*v y))
    (fun y=>Real.exp (u y)) z i j

/-- The mixed normal evolution equations for F and G, the common mixed
Hessian measurement, and both diagonal normal comparisons of (D.2).
All quantities are functions of the actual chart profiles. -/
def pairedEvolutionAt (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (z : V) : Prop :=
  let n:=Real.exp (u z)
  let A:=Real.exp (-u z-v z)
  let B:=Real.exp (v z)
  let p:=pd 2 P z
  let q:=pd 1 Q z
  let U:=A^2*p
  let V₂:=B^2*q
  let F:=fun y=>Real.exp (-u y-v y)^4*pd 2 P y
  let G:=fun y=>Real.exp (v y)^4*pd 1 Q y
  let K:=pairLapseHessian u v 1 1 z
  let Kh:=pairLapseHessian u v d₁ d₂ z
  Kh 0 1=K 0 1 ∧
    (d₁-d₂)*leafDrift P Q F z=2*(d₃-d₂)*(A/B)*K 0 1 ∧
    (d₁-d₂)*leafDrift P Q G z= -2*(d₃-d₁)*(B/A)*K 0 1 ∧
    d₃*Kh 0 0-d₁*K 0 0=(d₁-d₂)/(4*n*B^2)*(d₁/d₂*U^2+3*V₂^2) ∧
    d₃*Kh 1 1-d₂*K 1 1=(d₂-d₁)/(4*n*A^2)*(d₂/d₁*V₂^2+3*U^2)

/-- The pointwise logarithmic normal rows imply the intrinsic mixed
transport laws and (D.2) for both horizontal labels. -/
theorem intrinsic_pair_evolution {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (h1 : d₁≠0) (h2 : d₂≠0)
    (logs : pairedNormalLogAt u v P Q d₁ d₂ d₃ z) : pairedEvolutionAt u v P Q d₁ d₂ d₃ z := by
  let a:=fun y=> -u y-v y
  let n:=Real.exp (u z)
  let A:=Real.exp (a z)
  let B:=Real.exp (v z)
  have sa : ContDiffAt ℝ 2 a z:=su.neg.sub sv
  have met (c k : ℝ) (hc : c≠0) (hk : k≠0) := horizontal_lapse_hessians su (sa.differentiableAt (by decide)) (sv.differentiableAt (by decide)) hc hk
  have ex (t : ℝ) : Real.exp (2*t)=Real.exp t^2 := by rw [two_mul,Real.exp_add,pow_two]
  have prod : n*A*B=1 := by dsimp [n,A,B,a];rw [←Real.exp_add,←Real.exp_add,show u z+(-u z-v z)+v z=0 by ring,Real.exp_zero]
  have nz : n≠0:=Real.exp_ne_zero _
  have az : A≠0:=Real.exp_ne_zero _
  have bz : B≠0:=Real.exp_ne_zero _
  have ax : pd 1 a z= -pd 1 u z-pd 1 v z:=(first_leaf_log_partials su sv 1).1
  have ay : pd 2 a z= -pd 2 u z-pd 2 v z:=(first_leaf_log_partials su sv 2).1
  have read (c k : ℝ) (hc : c≠0) (hk : k≠0) :
      pairLapseHessian u v c k z 0 0=n*(pd 1 (pd 1 u) z+(pd 1 u z)^2+
        (pd 1 u z+pd 1 v z)*pd 1 u z-c*A^2/(k*B^2)*(pd 2 u z+pd 2 v z)*pd 2 u z) ∧
      pairLapseHessian u v c k z 1 1=n*(pd 2 (pd 2 u) z+(pd 2 u z)^2-pd 2 v z*pd 2 u z+
        k*B^2/(c*A^2)*pd 1 v z*pd 1 u z) ∧
      pairLapseHessian u v c k z 0 1=n*(2*pd 1 u z*pd 2 u z+pd 1 u z*pd 2 v z+
        pd 1 (pd 2 u) z-pd 2 u z*pd 1 v z) := by
    obtain ⟨x,y,m⟩:=met c k hc hk
    dsimp only at x y m
    rw [ax,ay,ex (a z),ex (v z)] at x
    rw [ex (a z),ex (v z)] at y
    rw [ay] at m
    refine ⟨x.trans ?_,y,m.trans ?_⟩ <;> dsimp only [n,A,B] <;> ring
  obtain ⟨x,y,m⟩:=read 1 1 one_ne_zero one_ne_zero
  obtain ⟨xh,yh,mh⟩:=read d₁ d₂ h1 h2
  obtain ⟨f,g,xx,yy⟩:=logs
  have ec : Real.exp (-(2*u z+2*v z))=A^2 := (leaf_metric_powers (u z) (v z)).2.1.trans (ex _)
  have en : Real.exp (2*u z)=n^2 := ex _
  have eb : Real.exp (2*v z)=B^2 := ex _
  rw [ec,en] at f
  rw [eb,en] at g
  rw [ec,eb,en] at xx yy
  have af : n^2*A^2=(A/B)*n := by field_simp [bz];linear_combination n*A*prod
  have bf : n^2*B^2=(B/A)*n := by field_simp [az];linear_combination n*B*prod
  refine ⟨mh.trans m.symm,?_,?_,?_,?_⟩
  · rw [m];linear_combination f+2*(d₃-d₂)*(2*pd 1 u z*pd 2 u z+pd 1 u z*pd 2 v z+pd 1 (pd 2 u) z-pd 2 u z*pd 1 v z)*af
  · rw [m];linear_combination g-2*(d₃-d₁)*(2*pd 1 u z*pd 2 u z+pd 1 u z*pd 2 v z+pd 1 (pd 2 u) z-pd 2 u z*pd 1 v z)*bf
  · rw [xh,x]
    change _=(d₁-d₂)/(4*n*B^2)*(d₁/d₂*(A^2*pd 2 P z)^2+3*(B^2*pd 1 Q z)^2)
    linear_combination (norm := (field_simp [nz,az,bz,h1,h2];ring)) n*xx
  · rw [yh,y]
    change _=(d₂-d₁)/(4*n*A^2)*(d₂/d₁*(B^2*pd 1 Q z)^2+3*(A^2*pd 2 P z)^2)
    linear_combination (norm := (field_simp [nz,az,bz,h1,h2];ring)) n*yy

/-- Both developed metrics yield all four normal comparisons throughout
a neighborhood in the original chart. Equality of the two mixed
Hessians is part of the conclusion. -/
theorem developed_pair_evolution {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) :
    ∀ᶠ y in 𝓝 F.base.coords,pairedEvolutionAt u v P Q d₁ d₂ d₃ y := by
  filter_upwards [shared_pair_curvature base p₁ p₂ p₃ law,law] with z r h
  apply intrinsic_pair_evolution (h.1.of_le (by decide)) (h.2.1.of_le (by decide)) p₁.ne' p₂.ne'
  exact measured_pair_normal_logs (h.1.of_le (by decide)) (h.2.1.of_le (by decide)) (h.2.2.1.of_le (by decide))
    (h.2.2.2.1.of_le (by decide)) p₁.ne' p₂.ne' r
end
end Ericksen.OneTwist
