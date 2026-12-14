import Ericksen.SectionJets
import Ericksen.ProlongationControl

namespace Ericksen.Phase
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Symmetric coefficient density μ times squared speed times the horizontal inverse metric. -/
def fluxSymbol (μ V : ℝ) (K : Sym) : Sym := (μ*V) • inverseForm K

def lowerCoeff (A : P → Sym) (x : P) : P := fun j =>
  partial₂ 0 (fun y => symRows (A y) 0 j) x + partial₂ 1 (fun y => symRows (A y) 1 j) x

def fluxComponent (A : P → Sym) (b : P → P) (i : Fin 2) (x : P) :=
  symRows (A x) i 0*b x 0+symRows (A x) i 1*b x 1

def fluxDiv (A : P → Sym) (b : P → P) (x : P) :=
  partial₂ 0 (fluxComponent A b 0) x+partial₂ 1 (fluxComponent A b 1) x

theorem divergence_reading (A : P → Sym) (b : P → P) {x : P}
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ b x) :
    fluxDiv A b x = contraction (A x) (phaseJac b x) + (lowerCoeff A x 0*b x 0+lowerCoeff A x 1*b x 1) := by
  have row (i j : Fin 2) : DifferentiableAt ℝ (fun y => symRows (A y) i j) x := by
    fin_cases i <;> fin_cases j <;> exact differentiableAt_pi.mp ha _
  have db := differentiableAt_pi.mp hb
  have product (i k : Fin 2) : partial₂ k (fluxComponent A b i) x =
      (symRows (A x) i 0*phaseJac b x k 0+b x 0*partial₂ k (fun y => symRows (A y) i 0) x) +
      (symRows (A x) i 1*phaseJac b x k 1+b x 1*partial₂ k (fun y => symRows (A y) i 1) x) := by
    unfold partial₂ fluxComponent phaseJac
    rw [fderiv_add ((row i 0).mul (db 0)) ((row i 1).mul (db 1)),fderiv_mul (row i 0) (db 0),fderiv_mul (row i 1) (db 1)]
    simp [partial₂]
  rw [fluxDiv,product,product]; simp [contraction,lowerCoeff,symRows]; ring

theorem lower_jets {S : Set P} (op : IsOpen S) {A : ℕ → P → Sym}
    (h : ∀ j, UniformJets 4 S (fun n x => A n x j)) (j : Fin 2) :
    UniformJets 3 S (fun n x => lowerCoeff (A n) x j) := by
  fin_cases j <;> exact ((h _).basisPartial 0).add op ((h _).basisPartial 1)

theorem flux_symbol_jets {S : Set P} (op : IsOpen S) {μ V : ℕ → P → ℝ} {K : ℕ → P → Sym}
    (mu : UniformJets 4 S μ) (v : UniformJets 4 S V)
    (metric : ∀ j, UniformJets 4 S (fun n x => K n x j)) (sep : Separated S (fun n x => discr (K n x))) (j : Fin 3) :
    UniformJets 4 S (fun n x => fluxSymbol (μ n x) (V n x) (K n x) j) := by
  have inv := (discr_jets op metric).inv op sep
  have factor := mu.mul op v
  fin_cases j
  · simpa only [fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_zero,div_eq_mul_inv] using factor.mul op ((metric 2).mul op inv)
  · simpa only [fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_one,head_cons,div_eq_mul_inv] using factor.mul op (((metric 1).neg op).mul op inv)
  · simpa only [fluxSymbol,Pi.smul_apply,smul_eq_mul,inverseForm,cons_val_two,head_cons,tail_cons,div_eq_mul_inv] using factor.mul op ((metric 0).mul op inv)

/-- The curvature of the difference of two section connections retains one
factor of the zoom. Section coordinates need only be C² for this identity. -/
theorem relative_curl (s t : OrbitSection) (b : P → P) {x : P} (ds : ContDiffAt ℝ 2 s.position x)
    (dt : ContDiffAt ℝ 2 t.position x) (hs : s.speed x≠0) (ht : t.speed x≠0)
    (cf : b =ᶠ[𝓝 x] fun y => t.connection y-s.connection y) :
    curl (phaseJac b x)=t.scale*t.curvatureCoeff x-s.scale*s.curvatureCoeff x := by
  have diff (u : OrbitSection) (du : ContDiffAt ℝ 2 u.position x) (pos : u.speed x≠0) (j : Fin 2) :
      DifferentiableAt ℝ (fun y => u.connection y j) x := by
    have vel : DifferentiableAt ℝ u.velocity x := by
      rw [show u.velocity=fun z => u.generator.field u.origin+u.scale • u.generator.rotation (u.position z) from funext u.velocity_eq]
      exact (((u.generator.rotation.differentiableAt.comp x (du.differentiableAt (by norm_num))).const_smul _).const_add _)
    have tans : DifferentiableAt ℝ (u.tangent j) x :=
      ((du.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    have dotd {a d : P → V} (ha : DifferentiableAt ℝ a x) (hd : DifferentiableAt ℝ d x) :
        DifferentiableAt ℝ (fun y => dot (a y) (d y)) x :=
      DifferentiableAt.sum (fun i _ => (differentiableAt_pi.mp ha i).mul (differentiableAt_pi.mp hd i))
    change DifferentiableAt ℝ (fun y => dot (u.velocity y) (u.tangent j y) / dot (u.velocity y) (u.velocity y)) x
    simp only [div_eq_mul_inv]
    exact (dotd vel tans).mul (((hasDerivAt_inv pos).hasFDerivAt.comp x (dotd vel vel).hasFDerivAt).differentiableAt)
  have element (i j : Fin 2) : phaseJac b x i j = phaseJac t.connection x i j-phaseJac s.connection x i j := by
    have eq : (fun y => b y j) =ᶠ[𝓝 x] fun y => t.connection y j-s.connection y j := cf.mono (fun y hy => congrFun hy j)
    simp only [phaseJac,partial₂,eq.fderiv_eq,fderiv_sub (diff t dt ht j) (diff s ds hs j),ContinuousLinearMap.sub_apply]
  rw [← s.connection_curvature ds hs,← t.connection_curvature dt ht]; simp only [curl,element]; ring

end
end Ericksen.Phase
