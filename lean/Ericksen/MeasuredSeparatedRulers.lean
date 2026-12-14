import Ericksen.SeparatedRulerRows
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The two log-length independences convert the Gauss and normal
equations of the developments into the symmetric separated rows at
the mark. Neither remaining horizontal derivative is assumed zero. -/
theorem measured_separated_rulers {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (p₁ : d₁≠0) (p₂ : d₂≠0)
    (ax : pd 1 (fun x=> -u x-v x) =ᶠ[𝓝 z] fun _=>0) (byz : pd 2 v =ᶠ[𝓝 z] fun _=>0)
    (g : pairedGaussCodazziAt u v P Q d₁ d₂ d₃ z) (r : pairedNormalLogAt u v P Q d₁ d₂ d₃ z) :
    let a:=fun y=> -u y-v y
    let A:=Real.exp (a z)
    let B:=Real.exp (v z)
    separatedRulerRows d₁ d₂ d₃ A B (A^4*pd 2 P z) (B^4*pd 1 Q z)
      (pd 2 a z) (pd 1 v z) (pd 2 (pd 2 a) z) (pd 1 (pd 1 v) z) := by
  intro a A B
  have sa : ContDiffAt ℝ 2 a z:=su.neg.sub sv
  have hA : A≠0:=Real.exp_ne_zero _
  have hB : B≠0:=Real.exp_ne_zero _
  have xx : pd 1 (pd 1 a) z=0:=by simpa [pd] using pd_congr ax 1
  have yy : pd 2 (pd 2 v) z=0:=by simpa [pd] using pd_congr byz 2
  obtain ⟨ax₁,ax₂⟩:=first_leaf_log_partials su sv 1
  obtain ⟨ay₁,ay₂⟩:=first_leaf_log_partials su sv 2
  change pd 2 a z=_ at ay₁
  change pd 2 (pd 2 a) z=_ at ay₂
  have ux : pd 1 u z= -pd 1 v z:=by rw [ax.self_of_nhds] at ax₁;linear_combination ax₁
  have uxx : pd 1 (pd 1 u) z= -pd 1 (pd 1 v) z:=by change pd 1 (pd 1 a) z=_ at ax₂;rw [xx] at ax₂;linarith
  have uy : pd 2 u z= -pd 2 a z:=by rw [byz.self_of_nhds] at ay₁;linear_combination ay₁
  have uyy : pd 2 (pd 2 u) z= -pd 2 (pd 2 a) z:=by rw [yy] at ay₂;linarith
  have ex (t:ℝ) : Real.exp (2*t)=Real.exp t^2 := by rw [two_mul,Real.exp_add,pow_two]
  have ec : Real.exp (-(2*u z+2*v z))=A^2:=(leaf_metric_powers (u z) (v z)).2.1.trans (ex _)
  have eb : Real.exp (2*v z)=B^2:=ex _
  have en : Real.exp (2*u z)=1/(A^2*B^2) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))).mpr
    simpa only [ec,eb,mul_assoc] using (leaf_metric_powers (u z) (v z)).1
  have N₁:=r.2.2.1;have N₂:=r.2.2.2
  rw [ec,eb,en,ux,uy,uxx,byz.self_of_nhds] at N₁
  rw [ec,eb,en,ux,uy,uyy,byz.self_of_nhds] at N₂
  have ga:=g.2.2
  have kx:=leaf_intrinsic_log_rate sa sv 1
  have ky:=leaf_intrinsic_log_rate sv sa 2
  change (d₃/d₁-1)*_+(d₃/d₂-1)*_= _ at ga
  dsimp only at kx ky
  rw [show _=_ from kx] at ga
  have ky' : -pd 2 (fun y=>pd 2 (fun t=>Real.exp (a t)) y/Real.exp (v y)) z/(A*B)=
      -(pd 2 (pd 2 a) z+(pd 2 a z-pd 2 v z)*pd 2 a z)/B^2 := by
    simpa only [mul_comm (Real.exp (v z)) (Real.exp (a z)),eb] using ky
  rw [ky',ex (a z),ax.self_of_nhds,byz.self_of_nhds] at ga
  change (d₃/d₁-1)*(_/A^2)+(d₃/d₂-1)*(_/B^2)= -(d₁-d₂)/4*(A^4*pd 2 P z*pd 2 P z/d₂-B^4*pd 1 Q z*pd 1 Q z/d₁) at ga
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (field_simp [hA,hB,p₁,p₂];ring)) ga
  · linear_combination (norm := (field_simp [hA,hB,p₁,p₂];ring)) N₁
  · linear_combination (norm := (field_simp [hA,hB,p₁,p₂];ring)) N₂
end
end Ericksen.OneTwist
