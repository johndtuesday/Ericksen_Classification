import Ericksen.PairedLeafCurvature

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
noncomputable section

/-- The transverse logarithmic expression in (E.2) is u_yy+u_y² when
Z=exp(2u−v) and v_y vanishes near the mark, including a stationary lapse. -/
theorem lapse_logarithmic_second {u v : V → ℝ} {z : V} (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z)
    (vy : pd 2 v =ᶠ[𝓝 z] fun _=>0) :
    let Z:=fun y=>Real.exp (2*u y-v y)
    pd 2 (pd 2 Z) z/(2*Z z)-(pd 2 Z z)^2/(4*Z z^2)=pd 2 (pd 2 u) z+(pd 2 u z)^2 := by
  intro Z
  have eq : (fun y=>2*u y-v y)=fun y=>2*u y+(-1)*v y := by funext y;ring
  have reg : ContDiffAt ℝ 2 (fun y=>2*u y-v y) z := (contDiffAt_const.mul su).sub sv
  have jet := leaf_jet_exp (f:=fun y=>2*u y-v y) reg
  rw [eq,leaf_jet_add (contDiffAt_const.mul su) (contDiffAt_const.mul sv),leaf_jet_scale su,leaf_jet_scale sv] at jet
  have f:=congrArg (fun a : LeafJet=>a.grad 2) jet
  have h:=congrArg (fun a : LeafJet=>a.hess 2 2) jet
  have vyy : pd 2 (pd 2 v) z=0 := by simpa [pd] using pd_congr vy 2
  simp only [leafJet,LeafJet.exponential,LeafJet.plus,LeafJet.scale,←eq,vy.self_of_nhds,vyy,mul_zero,add_zero] at f h
  simp only [neg_one_mul,←sub_eq_add_neg] at f h
  change pd 2 Z z=Z z*(2*pd 2 u z) at f
  change pd 2 (pd 2 Z) z=Z z*((2*pd 2 u z)*(2*pd 2 u z)+2*pd 2 (pd 2 u) z) at h
  rw [h,f];field_simp [show Z z≠0 from Real.exp_ne_zero _];ring

/-- Change from the three squared ruler lengths to the printed B, E, Z
normalization in (E.2), including both spectral coefficients. -/
theorem diagonal_to_lapse_comparison {u v Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (vy : pd 2 v =ᶠ[𝓝 z] fun _=>0) :
    let A:=Real.exp (2*u z);let C:=Real.exp (-(2*u z+2*v z));let b:=Real.exp (2*v z)
    (d₂-d₃)*(pd 2 (pd 2 u) z+pd 2 u z^2)+d₂*(1-d₃/d₁)*(b/C)*pd 1 u z*pd 1 v z=
      (d₁-d₂)*d₂/(4*d₁)*(b^2/(A*C))*pd 1 Q z^2 →
    let B:=fun y=>Real.exp (v y);let E:=fun y=>Real.exp (2*u y);let Z:=fun y=>Real.exp (2*u y-v y)
    (d₂-d₃)*(pd 2 (pd 2 Z) z/(2*Z z)-pd 2 Z z^2/(4*Z z^2))+
      d₂*(1-d₃/d₁)/2*B z^3*pd 1 B z*pd 1 E z=(d₁-d₂)*d₂/(4*d₁)*B z^2*(B z^2*pd 1 Q z)^2 := by
  intro A C b row B E Z
  have bb : b=B z^2 := by dsimp [b,B];rw [two_mul,Real.exp_add,pow_two]
  have cc : C=(A*b)⁻¹ := by dsimp [C,A,b];rw [Real.exp_neg,Real.exp_add]
  have ratio : b/C=A*B z^4 := by rw [cc,div_inv_eq_mul,bb];ring
  have inv : b^2/(A*C)=B z^6 := by
    rw [cc,bb];field_simp [show A≠0 from Real.exp_ne_zero _,show B z≠0 from Real.exp_ne_zero _];ring
  have bx : pd 1 B z=B z*pd 1 v z :=
    congrArg (fun a : LeafJet=>a.grad 1) (leaf_jet_exp sv)
  have ex : pd 1 E z=A*(2*pd 1 u z) := by
    have jet:=leaf_jet_exp (f:=fun y=>2*u y) (contDiffAt_const.mul su)
    rw [leaf_jet_scale su] at jet
    exact congrArg (fun a : LeafJet=>a.grad 1) jet
  rw [ratio,inv] at row
  rw [lapse_logarithmic_second su sv vy,bx,ex];linear_combination row

/-- The paired Cartesian rows imply the three printed mixed equations and
(E.2) after the initial transport reduction. This is a direct component
calculation, valid without assuming the sought transverse lapse conclusion. -/
theorem normal_equations_from_rows {u v Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z)
    (d1 : d₁≠0) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃)
    (vy : pd 2 v =ᶠ[𝓝 z] fun _=>0) (rows : pairedLeafRows u v Q z d₁ d₂ d₃) :
    adaptedNormalEquations u v Q (d₂-d₃) (d₂*(1-d₃/d₁)/2) ((d₁-d₂)*d₂/(4*d₁)) z := by
  let c:=Q z
  let U:=frozenReading u z c
  let Vv:=frozenReading v z c
  let q:=leafJet (residualShift Q z) z
  have vzero (i) : pd i (pd 2 v) z=0 := by simpa [pd] using pd_congr vy i
  have vu:=frozen_leaf_jets c su;have vv:=frozen_leaf_jets c sv;have qq:=frozen_leaf_jets c sq
  have zero : Vv.grad 2=0 := by simpa [Vv,frozenReading,vy.self_of_nhds] using vv.1 2
  have zero' : Vv.hess 0 2=0 := by simpa [Vv,frozenReading,vzero] using vv.2 0 2 (by decide)
  obtain ⟨t,x⟩:=leaf_paired_transport (Real.exp_ne_zero _) n₂₃ n₂₁ rows.1 rows.2
  obtain ⟨m,n,o⟩:=leaf_mixed_from_rows (Real.exp_ne_zero _) (Real.exp_ne_zero _) rows.1 zero zero' t x
  have diag:=leaf_diagonal_from_rows (Real.exp_ne_zero _) (Real.exp_ne_zero _) d1 rows.1 rows.2 zero
  have vsym:=leaf_jet_symmetric sv 2 1
  change pd 2 (pd 1 v) z=pd 1 (pd 2 v) z at vsym
  rw [residual_shift_jet sq] at o diag
  simp only [frozenReading,c] at m n o diag
  simp only [c] at vu vv qq
  simp only [vu.1,vu.2 _ 2 (by decide),vv.1,vv.2 _ 1 (by decide),qq.1,vsym,vzero,vy.self_of_nhds,
    if_pos,if_neg (by decide : (1:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠0),zero_mul,mul_zero,sub_zero] at m n o diag
  exact ⟨m,n,o,diagonal_to_lapse_comparison su sv vy diag⟩

end
end Ericksen.OneTwist
