import Ericksen.RadialDevelopment
import Ericksen.NormalizedStates
import Ericksen.AffineTransport

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local Compatibility
open scoped ContDiff

abbrev RulerColumns := Fin 3 → V
/-- Complete state, spatial frame, material frame, recentered inverse placement. -/
abbrev RulerData := Vec 17 × RulerColumns × RulerColumns × V

def frameRate (w : Vec 3) (x : Vec 9) (A : RulerColumns) (i : Fin 3) : RulerColumns :=
  fun j b => ∑ k, gamma w x i j k * A k b

def directorRate (d : Vec 3) (i : Fin 3) (X : RulerData) : RulerData :=
  (determining d i X.1,frameRate d (brackets X.1) X.2.1 i,
    frameRate (fun _ => 1) (brackets X.1) X.2.2.1 i,X.2.2.1 i)

/-- In current Cartesian coordinates the coefficient of director i is eᵢ[α]/dᵢ. -/
def cartesianRate (d : Vec 3) (α : Fin 3) (X : RulerData) : RulerData :=
  ∑ i, (X.2.1 i α/d i) • directorRate d i X

private theorem coeff_linear (i j k : Fin 3) (a : ℝ) (x : Vec 9) :
    coeff (a • x) i j k=a*coeff x i j k := by fin_cases i <;> fin_cases j <;> simp [coeff]

private theorem rate_linear (w : Vec 3) (a : ℝ) (x : Vec 9) (A : RulerColumns) (i : Fin 3) :
    frameRate w (a • x) A i=a • frameRate w x A i := by
  funext j b; simp only [frameRate,gamma,coeff_linear,smul_eq_mul,Pi.smul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

private theorem bracket_state (e : Fin 3 → V → V) (x : V → Vec 9) (z : V) :
    brackets (state17 e x z)=x z := by funext j; simp [brackets,into17,into15,state17,state15]

private theorem coeff_reg (i j k : Fin 3) :
    AnalyticOnNhd ℝ (fun X : RulerData => coeff (brackets X.1) i j k) univ := by
  intro z _
  have val (k : Fin 17) : AnalyticAt ℝ (fun X : RulerData => X.1 k) z :=
    ((ContinuousLinearMap.proj k : Vec 17 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  fin_cases i <;> fin_cases j <;> simp only [coeff,Fin.isValue,Fin.val_zero,Fin.val_one,
    Fin.reduceFinMk,brackets] <;> first | exact val _ | exact (val _).neg | exact analyticAt_const

private theorem frameRate_reg (w : Vec 3) (i : Fin 3) (A : RulerData → RulerColumns)
    (a : AnalyticOnNhd ℝ A univ) : AnalyticOnNhd ℝ (fun X : RulerData => frameRate w (brackets X.1) (A X) i) univ := by
  intro z _
  apply AnalyticAt.pi; intro j; apply AnalyticAt.pi; intro b
  apply Finset.univ.analyticAt_sum; intro k _
  have entry := ((ContinuousLinearMap.proj b : V →L[ℝ] ℝ).analyticAt _).comp
    (((ContinuousLinearMap.proj k : RulerColumns →L[ℝ] V).analyticAt _).comp (a z trivial))
  have C (i j k) := coeff_reg i j k z trivial
  dsimp only [gamma]; simp only [smul_eq_mul]
  exact (analyticAt_const.mul (((analyticAt_const.mul (C i j k)).sub (analyticAt_const.mul (C j k i))).add
    (analyticAt_const.mul (C k i j)))).mul entry

private theorem eval_analytic {n} (P : Poly n) (x : Vec n) : AnalyticAt ℝ (fun z => MvPolynomial.eval z P) x := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : Vec n => r) x)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul ((ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ).analyticAt x)

theorem cartesianRate_analytic (d : Vec 3) (α : Fin 3) : AnalyticOnNhd ℝ (cartesianRate d α) univ := by
  intro z _
  apply Finset.univ.analyticAt_sum; intro i _
  have a0 : AnalyticOnNhd ℝ (fun X : RulerData => X.2.1) univ := fun _ _ => analyticAt_fst.comp analyticAt_snd
  have a1 : AnalyticOnNhd ℝ (fun X : RulerData => X.2.2.1) univ := fun _ _ => (analyticAt_fst.comp analyticAt_snd).comp analyticAt_snd
  have sc : AnalyticAt ℝ (fun X : RulerData => X.2.1 i α/d i) z := by
    simp only [div_eq_mul_inv]; exact (((ContinuousLinearMap.proj α : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _).comp (a0 z trivial))).mul analyticAt_const
  apply sc.smul
  have det : AnalyticAt ℝ (fun X : RulerData => determining d i X.1) z :=
    AnalyticAt.pi (fun j => (eval_analytic (circuit d (geometricRhs d) i j) _).comp analyticAt_fst)
  have g := frameRate_reg d i (fun X => X.2.1) a0 z trivial
  have m := frameRate_reg (fun _ => 1) i (fun X => X.2.2.1) a1 z trivial
  have col : AnalyticAt ℝ (fun X : RulerData => X.2.2.1 i) z :=
    ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _).comp (a1 z trivial)
  exact det.prod (g.prod (m.prod col))

def chartReading (c : Chart) (d : Vec 3) (U : V → Mat) (δ : ℝ) (base z : V) : RulerData :=
  let e := eigenFrame d U
  let y := base+δ • z
  (dilation δ (state17 e (measured e d) y),fun i => e i y,
    fun i b => velocity e (fun b z => inverseCoord c z b) i b y,
    δ⁻¹ • (inverseCoord c y-inverseCoord c base))

private theorem velocity_id (e : Fin 3 → V → V) (i a : Fin 3) :
    velocity e (fun b (z : V) => z b) i a = fun z => e i z a := by
  funext z; exact congrArg (fun L : V →L[ℝ] ℝ => L (e i z))
    (ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.fderiv

/-- Directional differentiation of four blocks in a genuine Cartesian chart, at equal
scale δ in both bodies. The polynomial vector fields do not depend on that scale. -/
theorem chartReading_equation (c : Chart) (d : Vec 3) (positive : ∀ i, 0<d i) (U : V → Mat)
    {P : Set V} (sub : P⊆c.target) (h : SmoothSystem P (eigenFrame d U) (measured (eigenFrame d U) d) d)
    (spect : ∀ z∈P, (U z).transpose*U z=1 ∧ spatialB c z=BlockStress.conjugate (U z) (Matrix.diagonal d))
    (base : V) {δ : ℝ} (nz : δ≠0) {z : V} (hz : base+δ • z∈P) :
    DifferentiableAt ℝ (chartReading c d U δ base) z ∧ ∀ α,
      fderiv ℝ (chartReading c d U δ base) z (basisVector α)=cartesianRate d α (chartReading c d U δ base z) := by
  let e := eigenFrame d U
  let x := measured e d
  let S := state17 e x
  let D := fun z : V => base+δ • z
  let y := D z
  let ψ := inverseCoord c
  let A := fun y i b => velocity e (fun b z => ψ z b) i b y
  let B := fun y i => e i y
  have gr (y) (hy : y∈P) := chart_grams c d positive U (sub hy) (spect y hy).1 (spect y hy).2
  have hb (y) (hy : y∈P) := measured_brackets e d (fun i => (positive i).ne') y (gr y hy).1
  have inv (y) (hy : y∈P) : ContDiffAt ℝ ∞ ψ y := c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hy))
  let mat := of_development h.op e x (fun b z => ψ z b) (fun _ => 1) (fun _ => one_ne_zero) h.he
    (fun y hy b => (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt.comp y (inv y hy))
    hb (fun y hy => (gr y hy).2)
  let cur := of_development h.op e x (fun b z => z b) d (fun i => (positive i).ne') h.he
    (fun _ _ b => (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt) hb
    (fun y hy => by simpa only [velocity_id] using (gr y hy).1)
  have sreg := (h.state_smooth hz).differentiableAt (by simp)
  have areg (i b) : DifferentiableAt ℝ (fun w => A w i b) y :=
    (mat.regular y hz i b).differentiableAt (by norm_num)
  have ag (i) : DifferentiableAt ℝ (fun w => A w i) y := differentiableAt_pi.mpr (areg i)
  have bg (i) : DifferentiableAt ℝ (fun w => B w i) y := (h.he y hz i).differentiableAt (by simp)
  have da : DifferentiableAt ℝ A y := differentiableAt_pi.mpr ag
  have db : DifferentiableAt ℝ B y := differentiableAt_pi.mpr bg
  have di := (inv y hz).differentiableAt (by simp)
  have dz : HasFDerivAt D (δ • ContinuousLinearMap.id ℝ V) z :=
    ((hasFDerivAt_id z).const_smul δ).const_add base
  let SS := fun y => dilation δ (S y)
  let V0 := fun y => δ⁻¹ • (ψ y-ψ base)
  let H := fun y => (SS y,B y,A y,V0 y)
  have ds (j) : DifferentiableAt ℝ (fun y => SS y j) y :=
    ((differentiableAt_pi.mp sreg j).const_mul (δ^weight j))
  have ds' := differentiableAt_pi.mpr ds
  have dv : DifferentiableAt ℝ V0 y := (di.sub_const _).const_smul _
  have dh : DifferentiableAt ℝ H y := ds'.prodMk (db.prodMk (da.prodMk dv))
  have eq : chartReading c d U δ base=H ∘ D := rfl
  have scaleD (v : V) : fderiv ℝ (chartReading c d U δ base) z v=δ • fderiv ℝ H y v := by
    rw [eq,fderiv_comp _ dh dz.differentiableAt,dz.fderiv]; exact (fderiv ℝ H y).map_smul δ v
  have single (i : Fin 3) : fderiv ℝ (chartReading c d U δ base) z (e i y)=directorRate d i (H y) := by
    rw [scaleD,show fderiv ℝ H y=_ from ds'.fderiv_prodMk (db.prodMk (da.prodMk dv)),
      db.fderiv_prodMk (da.prodMk dv),da.fderiv_prodMk dv]
    apply Prod.ext
    · funext j
      change δ*((fderiv ℝ SS y (e i y)) j)=determining d i (dilation δ (S y)) j
      rw [fderiv_pi ds,determining_scale h hz]
      change δ*(fderiv ℝ (fun y => δ^weight j*S y j) y (e i y))=_
      rw [fderiv_const_mul (differentiableAt_pi.mp sreg j)]
      have eqs := h.follows_circuit y hz i j
      change fderiv ℝ (fun y => S y j) y (e i y)=determining d i (S y) j at eqs
      change δ*(δ^weight j*fderiv ℝ (fun y => S y j) y (e i y))=δ^(weight j+1)*determining d i (S y) j
      rw [eqs,pow_succ]; ring
    · apply Prod.ext
      · funext j b
        change δ*((fderiv ℝ B y (e i y)) j b)=frameRate d (brackets (dilation δ (S y))) (B y) i j b
        rw [(block_dilation ..).1,bracket_state,rate_linear,fderiv_pi bg]
        have reg := differentiableAt_pi.mp (bg j)
        change δ*((fderiv ℝ (e j) y (e i y)) b)=_
        rw [fderiv_pi reg]
        have eqb := cur.connection y hz i j b
        simpa only [cur,of_development,velocity_id] using congrArg (δ*·) eqb
      · apply Prod.ext
        · funext j b
          change δ*((fderiv ℝ A y (e i y)) j b)=frameRate _ (brackets (dilation δ (S y))) (A y) i j b
          rw [(block_dilation ..).1,bracket_state,rate_linear,fderiv_pi ag]
          change δ*((fderiv ℝ (fun w => A w j) y (e i y)) b)=_
          rw [fderiv_pi (areg j)]
          exact congrArg (δ*·) (mat.connection y hz i j b)
        · funext b
          change (δ • fderiv ℝ V0 y (e i y)) b=A y i b
          rw [show fderiv ℝ V0 y=_ from ((di.hasFDerivAt.sub_const _).const_smul δ⁻¹).fderiv]
          simp only [ContinuousLinearMap.smul_apply,smul_smul,mul_inv_cancel₀ nz,one_smul]
          rw [fderiv_pi (differentiableAt_pi.mp di)]; rfl
  refine ⟨eq ▸ dh.comp z dz.differentiableAt,?_⟩
  intro α
  conv_lhs => rw [← ruler_expansion d (B y) (gr y hz).1 (fun i => (positive i).ne') (basisVector α),map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl; intro i _
  rw [show B y i=e i y from rfl,single]
  simp [rulerCoords,basisVector,H,B,eq,D,y]

end
end Ericksen.Frame
