import Ericksen.IntrinsicLeafRates
import Ericksen.SharedPairRulerRows
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Both Codazzi separations and the Gauss comparison (D.1) in the
original coordinates, in the notation A,B,p,q,F,G of p. 86. -/
def pairedGaussCodazziAt (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (y : V) : Prop :=
  let A:=fun z=>Real.exp (-u z-v z)
  let B:=fun z=>Real.exp (v z)
  let p:=pd 2 P
  let q:=pd 1 Q
  let f:=fun z=>A z^4*p z
  let g:=fun z=>B z^4*q z
  let kx:= -pd 1 (fun z=>pd 1 B z/A z) y/(A y*B y)
  let ky:= -pd 2 (fun z=>pd 2 A z/B z) y/(A y*B y)
  pd 2 f y=0 ∧ pd 1 g y=0 ∧
    (d₃/d₁-1)*kx+(d₃/d₂-1)*ky= -(d₁-d₂)/4*(f y*p y/d₂-g y*q y/d₁)

/-- Converting the measured rows to actual partials gives the two
separations and the intrinsic Gauss equation at the mark. -/
theorem measured_pair_gauss_codazzi {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z)
    (h1 : d₁≠0) (h2 : d₂≠0) (h3 : d₃≠0) (ne : d₁≠d₂)
    (rows : twoRulerLeafRows u v P Q d₁ d₂ d₃ z) : pairedGaussCodazziAt u v P Q d₁ d₂ d₃ z := by
  have cod:=paired_codazzi_separation (Real.exp_ne_zero _) (Real.exp_ne_zero _) ne rows.1 rows.2
  have ga:=paired_gauss_comparison (Real.exp_ne_zero _) (Real.exp_ne_zero _) (Real.exp_ne_zero _) h1 h2 h3 rows.1 rows.2
  have hu:=double_leaf_profile (P z) (Q z) su
  have hv:=double_leaf_profile (P z) (Q z) sv
  have hp:=double_leaf_horizontal_jet (P z) (Q z) (P z) sp
  have hq:=double_leaf_horizontal_jet (P z) (Q z) (Q z) sq
  have hx : (1:Fin 3)≠0:=by decide
  have hy : (2:Fin 3)≠0:=by decide
  simp only [hu.1 _ hx,hu.1 _ hy,hv.1 _ hx,hv.1 _ hy,hp.1 _ hy,hq.1 _ hx,
    hp.2 _ _ hy hy,hq.2 _ _ hx hx] at cod
  simp only [hu.1 _ hx,hu.1 _ hy,hv.1 _ hx,hv.1 _ hy,hp.1 _ hy,hq.1 _ hx,
    hu.2 _ _ hy hy,hv.2 _ _ hy hy,hv.2 _ _ hx hx] at ga
  let a:=fun y=> -u y-v y
  have sa : ContDiffAt ℝ 2 a z:=su.neg.sub sv
  have ax:=first_leaf_log_partials su sv 1
  have ay:=first_leaf_log_partials su sv 2
  have kx:=leaf_intrinsic_log_rate sa sv 1
  have ky:=leaf_intrinsic_log_rate sv sa 2
  obtain ⟨vol,c,c₄,b₄⟩:=leaf_metric_powers (u z) (v z)
  change pd 2 (fun y=>Real.exp (a y)^4*pd 2 P y) z=0 ∧ pd 1 (fun y=>Real.exp (v y)^4*pd 1 Q y) z=0 ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [leaf_power_shear_partial (sa.differentiableAt (by decide)) sp,show pd 2 a z=_ from ay.1]
    linear_combination (Real.exp (a z))^4*cod.1
  · rw [leaf_power_shear_partial (sv.differentiableAt (by decide)) sq]
    linear_combination (Real.exp (v z))^4*cod.2
  dsimp only [pairedGaussCodazziAt] at *
  change (d₃/d₁-1)*(-pd 1 (fun y=>pd 1 (fun x=>Real.exp (v x)) y/Real.exp (a y)) z/(Real.exp (a z)*Real.exp (v z)))+
    (d₃/d₂-1)*(-pd 2 (fun y=>pd 2 (fun x=>Real.exp (a x)) y/Real.exp (v y)) z/(Real.exp (a z)*Real.exp (v z)))=_
  rw [kx,mul_comm (Real.exp (a z)) (Real.exp (v z)),ky]
  rw [show pd 1 a z=_ from ax.1,show pd 2 a z=_ from ay.1,show pd 2 (pd 2 a) z=_ from ay.2]
  rw [vol,mul_one,c₄,b₄,c] at ga
  convert ga using 1 <;> dsimp only [a] <;> ring

/-- Lemma D.1 and (D.1) from two actual Cartesian developments on a
common marked chart. Positive weights and distinct horizontal weights
suffice even without unit product of the three constant weights. -/
theorem developed_pair_gauss_codazzi {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (ne : d₁≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) :
    ∀ᶠ y in 𝓝 F.base.coords,pairedGaussCodazziAt u v P Q d₁ d₂ d₃ y := by
  filter_upwards [shared_pair_curvature base p₁ p₂ p₃ law,law] with z rows h
  exact measured_pair_gauss_codazzi (h.1.of_le (by decide)) (h.2.1.of_le (by decide)) (h.2.2.1.of_le (by decide))
    (h.2.2.2.1.of_le (by decide)) p₁.ne' p₂.ne' p₃.ne' ne rows
end
end Ericksen.OneTwist
