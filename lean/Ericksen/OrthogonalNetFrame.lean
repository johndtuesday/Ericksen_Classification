import Ericksen.NormalizedPrincipalNet
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The spatial unit principal directions pulled back to the normalized
parameter domain: the i-th coordinate direction divided by its Lamé length. -/
def netFrameField (L : Fin 3 → V → ℝ) (i : Fin 3) (y : V) : V := Real.exp (-L i y) • basisVector i

/-- The derivative of a scalar in the physical unit principal direction. -/
def netD (L : Fin 3 → V → ℝ) (i : Fin 3) (g : V → ℝ) (y : V) : ℝ := along (netFrameField L i) g y

/-- The six off-diagonal bend readings in the paper's row order p,r,q,u,s,v,
as measured by the normalized coordinate lengths. -/
def netBends (L : Fin 3 → V → ℝ) (y : V) : Vec 6 :=
  ![netD L 2 (L 1) y,-netD L 1 (L 2) y,-netD L 2 (L 0) y,
    netD L 0 (L 2) y,netD L 1 (L 0) y,-netD L 0 (L 1) y]

/-- The nine ordered bracket slots for pairs 12, 13, and 23 in paper labels. -/
def netBracketSlots (B : Vec 6) : Vec 9 := ![B 4,B 5,0,-B 2,0,-B 3,0,B 0,B 1]

/-- Directional differentiation is exactly exp(−Lᵢ) times a Cartesian
parameter derivative, including for the six measured bending rates. -/
theorem netD_eq (L : Fin 3 → V → ℝ) (i : Fin 3) (g : V → ℝ) (y : V) :
    netD L i g y=Real.exp (-L i y)*pd i g y := by simp [netD,along,netFrameField,pd]

/-- The normalized vector fields map back to the original spatial unit
directors, with the same labels and signs. -/
theorem net_frame_push {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) : ∀ᶠ y in 𝓝 F.base.coords,∀ i,
    fderiv ℝ (placed F) y (netFrameField L i y)=principalColumn f.axes i (placed F y) := by
  filter_upwards [net.2.2.2] with y h
  intro i
  rw [netFrameField,map_smul]
  change Real.exp (-L i y) • pd i (placed F) y=_
  simp only [h.2.2.1 i,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

/-- Smoothness of all six bend readings in a smooth normalized chart. -/
theorem net_bends_smooth {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) :
    ∀ k,ContDiffAt ℝ ∞ (fun t=>netBends L t k) y := by
  have sm (i j : Fin 3) : ContDiffAt ℝ ∞ (netD L i (L j)) y:=by
    simp_rw [funext (netD_eq L i (L j))]
    exact (reg i).neg.exp.mul (pd_smooth (reg j) i)
  intro k;fin_cases k
  exact sm 2 1
  exact (sm 1 2).neg
  exact (sm 2 0).neg
  exact sm 0 2
  exact sm 1 0
  exact (sm 0 1).neg

/-- The entire displayed matrix DᵢLⱼ follows by differentiating the
zero sum. No diagonal derivative is taken as additional data. -/
theorem net_log_gradient {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y)
    (zero : ∀ᶠ z in 𝓝 y,∑ i,L i z=0) (i j : Fin 3) :
    let B:=netBends L y
    netD L i (L j) y= ![![B 5-B 3,-B 5,B 3],![B 4,B 1-B 4,-B 1],![-B 2,B 0,B 2-B 0]] i j := by
  have eq : (fun z=>L 0 z+L 1 z+L 2 z)=ᶠ[𝓝 y] fun _=>0:=by simpa only [Fin.sum_univ_three] using zero
  have d (k : Fin 3) : netD L k (L 0) y+netD L k (L 1) y+netD L k (L 2) y=0 := by
    have q:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (netFrameField L k y)
    simpa only [fderiv_add ((reg 0).add (reg 1) |>.differentiableAt (by decide)) ((reg 2).differentiableAt (by decide)),
      fderiv_add ((reg 0).differentiableAt (by decide)) ((reg 1).differentiableAt (by decide)),
      ContinuousLinearMap.add_apply,fderiv_const,ContinuousLinearMap.zero_apply,netD,along] using q
  fin_cases i <;> fin_cases j
  · change netD L 0 (L 0) y=-netD L 0 (L 1) y-netD L 0 (L 2) y
    linarith only [d 0]
  · exact (neg_neg _).symm
  · rfl
  · rfl
  · change netD L 1 (L 1) y=-netD L 1 (L 2) y-netD L 1 (L 0) y
    linarith only [d 1]
  · exact (neg_neg _).symm
  · exact (neg_neg _).symm
  · rfl
  · change netD L 2 (L 2) y=-netD L 2 (L 0) y-netD L 2 (L 1) y
    linarith only [d 2]

/-- The Lie bracket in a normalized orthogonal chart has just its two
coordinate components. Its signs follow by differentiating the two inverse lengths. -/
theorem net_frame_bracket {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) (i j : Fin 3) :
    bracket (netFrameField L i) (netFrameField L j) y=
      netD L j (L i) y • netFrameField L i y-netD L i (L j) y • netFrameField L j y := by
  have der (a b : Fin 3) :
      fderiv ℝ (netFrameField L a) y (netFrameField L b y)=
        -(netD L b (L a) y) • netFrameField L a y := by
    have h:=(((reg a).differentiableAt (by decide)).hasFDerivAt.neg.exp.smul_const (basisVector a)).fderiv
    unfold netFrameField
    change fderiv ℝ (fun z=>Real.exp (-L a z) • basisVector a) y _=_
    rw [h];simp [netD,along,netFrameField,smul_smul,mul_comm,mul_left_comm,mul_assoc]
  rw [bracket,der,der,neg_smul,neg_smul];abel

/-- All ordered brackets agree with the three signed brackets displayed
on p. 92, in the nine-slot convention used by the curvature importer. -/
theorem net_bracket_expansion {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) (i j : Fin 3) :
    bracket (netFrameField L i) (netFrameField L j) y=
      ∑ k,coeff (netBracketSlots (netBends L y)) i j k • netFrameField L k y := by
  rw [net_frame_bracket reg]
  fin_cases i <;> fin_cases j <;> simp [coeff,netBracketSlots,netBends,Fin.sum_univ_three,idx,finProdFinEquiv,sub_eq_add_neg,add_comm]
end
end Ericksen.OneTwist
