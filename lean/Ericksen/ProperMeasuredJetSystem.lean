import Ericksen.ProperJetPropagation
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Matrix
open private Ericksen.Phase.norm_jets Ericksen.Phase.particular_jets from Ericksen.MeasuredJetBounds

/-- All derivatives of the split coefficients are controlled when the
normalized forcing has bounded jets and the symbol normal has a norm margin. -/
theorem proper_measured_row_jets {S : Set P} (op : IsOpen S) {a c : ℕ → P → Sym}
    {src : ℕ → P → Sym} {η : ℕ → ℝ} {k : ℕ}
    (ha : UniformJets (k+1) S a) (hc : UniformJets (k+1) S c)
    (ns : Separated S (fun n x=>dot (normal (a n x) (c n x)) (normal (a n x) (c n x))))
    (hs : ∀ j,UniformJets k S (fun n x=>(η n)⁻¹*src n x j)) (i j : Fin 2) (d : Fin 4) :
    UniformJets k S (fun n x=>(measuredRows (a n) (c n) (lowerCoeff (a n)) (lowerCoeff (c n)) (src n) (η n)).row i j x d) := by
  have la {f : ℕ → P → Sym} (hf : UniformJets (k+1) S f) (u : Fin 2) :
      UniformJets k S (fun n x=>lowerCoeff (f n) x u):=by
    have q (v : Fin 3) := hf.map op (ContinuousLinearMap.proj v)
    fin_cases u <;> exact ((q _).basisPartial 0).add op ((q _).basisPartial 1)
  have p (j) := ha.lower.map op (ContinuousLinearMap.proj j)
  have q (j) := hc.lower.map op (ContinuousLinearMap.proj j)
  have p0 (l : Fin 2) := Ericksen.Phase.particular_jets op p q ns (UniformJets.const 0) ((la ha l).neg op) ((la hc l).neg op) i j
  have ps := Ericksen.Phase.particular_jets op p q ns (hs 0) (hs 1) (hs 2) i j
  have hn := Ericksen.Phase.norm_jets op p q
  fin_cases d
  · exact p0 0
  · exact p0 1
  · fin_cases i <;> fin_cases j <;> exact hn _
  · exact ps

/-- Fixed scalar rescaling commutes with the measured free component at
every point where the original phase is differentiable. -/
theorem proper_scaled_free (a c : Sym) (b : P → P) (t : ℝ) {z : P} (db : DifferentiableAt ℝ b z) :
    freePart a c (phaseJac (fun x=>t • b x) z)=t*freePart a c (phaseJac b z) := by
  have e (i j : Fin 2) : phaseJac (fun x=>t • b x) z i j=t*phaseJac b z i j:=
    DFunLike.congr_fun (((differentiableAt_pi.mp db j).hasFDerivAt.const_mul t).fderiv) (basisVector i)
  simp [freePart,dot,Fin.sum_univ_three,e];ring

/-- The norm of the normalized augmented state at the marked label is at
most one for the phase-plus-free-scalar-plus-positive-scale amplitude. -/
theorem proper_free_base_bound (a c : Sym) (b : P → P) (p : P) {ε : ℝ} (pos : 0<ε) (db : DifferentiableAt ℝ b p) :
    let V:=freePart a c (phaseJac b p)
    let η:=‖b p‖+|V|+ε
    let f:=fun x=>η⁻¹ • b x
    ‖(f p,freePart a c (phaseJac f p))‖≤1 := by
  dsimp only
  let v:=freePart a c (phaseJac b p)
  let η:=‖b p‖+|v|+ε
  have nz : 0<η:=by dsimp [η];positivity
  rw [Prod.norm_def,max_le_iff,norm_smul,proper_scaled_free _ _ _ _ db,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  change |η⁻¹| *‖b p‖≤1 ∧ |η⁻¹| *|v|≤1
  rw [abs_of_pos (inv_pos.mpr nz)]
  constructor <;> rw [inv_mul_le_iff₀ nz, mul_one] <;> dsimp [η] <;> linarith [norm_nonneg (b p),abs_nonneg v]

/-- The three measured equations and the two reciprocal margins yield
all orders of the normalized physical phase on one ball. The positive
scale and both based quantities determine the amplitude. -/
theorem proper_measured_free_bound {p : P} {R : ℝ} (rpos : 0<R)
    (a c : ℕ → P → Sym) (b : ℕ → P → P) (F : ℕ → P → Sym) (ε : ℕ → ℝ)
    (pos : ∀ n,0<ε n) (jets : ∀ k,UniformJets k (ball p R) a ∧ UniformJets k (ball p R) c ∧
      UniformJets k (ball p R) b ∧ UniformJets k (ball p R) F)
    (ns : Separated (ball p R) (fun n z=>dot (normal (a n z) (c n z)) (normal (a n z) (c n z))))
    (ds : Separated (ball p R) (fun n z=>discr (normal (a n z) (c n z))))
    (eqs : ∀ n z,z∈ball p R → curl (phaseJac (b n) z)=ε n*F n z 0 ∧
      fluxDiv (a n) (b n) z=ε n*F n z 1 ∧ fluxDiv (c n) (b n) z=ε n*F n z 2) :
    let η:=fun n=>‖b n p‖+|freePart (a n p) (c n p) (phaseJac (b n) p)|+ε n
    ∀ k,UniformJets k (ball p R) (fun n x=>(η n)⁻¹ • b n x) := by
  let η:=fun n=>‖b n p‖+|freePart (a n p) (c n p) (phaseJac (b n) p)|+ε n
  let S:=ball p R
  have op : IsOpen S:=isOpen_ball
  let src:=fun n z=>ε n • F n z
  let T:=fun n=>measuredRows (a n) (c n) (lowerCoeff (a n)) (lowerCoeff (c n)) (src n) (η n)
  let f:=fun n x=>(η n)⁻¹ • b n x
  let N:=fun n z=>normal (a n z) (c n z)
  let v:=fun n x=>freePart (a n x) (c n x) (phaseJac (f n) x)
  let Z:=fun n x=>(f n x,v n x)
  have le (n) : ε n≤η n:=by dsimp [η];linarith [norm_nonneg (b n p),abs_nonneg (freePart (a n p) (c n p) (phaseJac (b n) p))]
  have ep (n) := (pos n).trans_le (le n)
  have den (n z) (hz : z∈S) : dot (N n z) (N n z)≠0:=by
    obtain ⟨d,hd,h⟩:=ns;exact abs_pos.mp (hd.trans_le (h n z hz))
  have indep (n z) (hz : z∈S) : independent (a n z) (c n z):=by
    intro h;apply den n z hz;change N n z=0 at h;rw [h];simp [dot]
  have row (k i j d) : UniformJets k S (fun n x=>(T n).row i j x d):=by
    apply proper_measured_row_jets op (jets (k+1)).1 (jets (k+1)).2.1 ns
    intro j
    have par : UniformJets k S (fun n _=>(η n)⁻¹*ε n):=UniformJets.param _ ⟨1,zero_le_one,fun n=>by
      rw [Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr (ep n)) (pos n)),inv_mul_le_iff₀ (ep n),mul_one];exact le n⟩
    simpa only [src,Pi.smul_apply,smul_eq_mul,mul_assoc] using par.mul op ((jets k).2.2.2.map op (ContinuousLinearMap.proj j))
  have sb (k : ℕ) (n z) (hz : z∈S) : ContDiffAt ℝ k (f n) z:=contDiffAt_const.smul ((jets k).2.2.1.regular n z hz)
  have sv (k : ℕ) (n z) (hz : z∈S) : ContDiffAt ℝ k (v n) z:=by
    have nc (j : Fin 3) := (Ericksen.Phase.norm_jets op (fun j=>(jets k).1.map op (ContinuousLinearMap.proj j))
      (fun j=>(jets k).2.1.map op (ContinuousLinearMap.proj j)) j).regular n z hz
    have jac (i j : Fin 2) : ContDiffAt ℝ k (fun x=>phaseJac (f n) x i j) z :=
      ((contDiffAt_pi.mp (sb (k+1) n z hz) j).fderiv_right (by simp)).clm_apply contDiffAt_const
    have d : ContDiffAt ℝ k (fun x=>dot (N n x) (N n x)) z:=ContDiffAt.sum (fun j _=>(nc j).mul (nc j))
    apply ContDiffAt.div _ d (den n z hz)
    change ContDiffAt ℝ k (fun x=>dot (N n x) ![phaseJac (f n) x 0 0,phaseJac (f n) x 0 1,phaseJac (f n) x 1 1]) z
    simp [dot,Fin.sum_univ_three];exact (((nc 0).mul (jac 0 0)).add ((nc 1).mul (jac 0 1))).add ((nc 2).mul (jac 1 1))
  have db (n z) (hz : z∈S) := ((jets 1).2.2.1.regular n z hz).differentiableAt (by norm_num)
  have base (n) : ‖Z n p‖≤1:=proper_free_base_bound _ _ _ _ (pos n) (db _ _ (mem_ball_self rpos))
  apply fun k=>(proper_state_jets T Z base (fun k n z hz=>(sb k n z hz).prodMk (sv k n z hz)) row ds ?_ k).map op (ContinuousLinearMap.fst ℝ P ℝ)
  intro n z hz u
  apply split_prolongation _ _ _ _ (sb 2 n z hz) ((sv 1 n z hz).differentiableAt (by norm_num))
    (fun i j d=>((row 1 i j d).regular n z hz).differentiableAt (by norm_num))
  · obtain ⟨d,hd,h⟩:=ds;exact abs_pos.mp (hd.trans_le (h n z hz))
  · apply Filter.mem_of_superset (op.mem_nhds hz)
    intro x hx
    obtain ⟨curlE,plus,minus⟩:=eqs n x hx
    rw [divergence_reading _ _ (((jets 1).1.regular n x hx).differentiableAt (by norm_num)) (db _ _ hx)] at plus
    rw [divergence_reading _ _ (((jets 1).2.1.regular n x hx).differentiableAt (by norm_num)) (db _ _ hx)] at minus
    exact measured_split _ _ _ _ (src n) _ _ _ (db _ _ hx) (indep _ _ hx) curlE (eq_sub_of_add_eq plus) (eq_sub_of_add_eq minus)

end
end Ericksen.Plane.Dilation
