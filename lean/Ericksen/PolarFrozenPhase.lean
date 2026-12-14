import Ericksen.PhysicalPoleLogMetrics
import Ericksen.PolarEnvelopeZoom
import Ericksen.ProperAffineSchurRigidity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff
open private Ericksen.Phase.translated_affine from Ericksen.CylindricalPhase

/-- The lifted punctured disk of log-radius below a finite endpoint. -/
def poleLogDisk (b : ℝ) : Set P := {x | x 0<b}

/-- Both spatial directions remain available on the entire convex lifted disk. -/
theorem pole_log_disk_open_convex (b : ℝ) : IsOpen (poleLogDisk b) ∧ Convex ℝ (poleLogDisk b) := by
  refine ⟨isOpen_lt (continuous_apply 0) continuous_const,?_⟩
  intro x hx y hy t s ht hs sum
  change t*x 0+s*y 0<b
  change x 0<b at hx;change y 0<b at hy
  rcases ht.eq_or_lt with h|h
  · have st : s=1:=by linarith
    simp [←h,st,hy]
  · nlinarith only [mul_pos h (sub_pos.mpr hx),mul_nonneg hs (sub_nonneg.mpr hy.le),congrArg (fun z : ℝ=>z*b) sum]

/-- The two co-closure symbols are independent whenever the positive symmetric
relative transverse metric has two distinct eigenvalues against the identity. -/
theorem pole_metric_symbols_independent (N : Matrix (Fin 2) (Fin 2) ℝ) (sym : N.transpose=N)
    (eig : ∃ a b : ℝ,0<a ∧ a<b ∧ ∀ s : ℝ,(N-s • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ s=a ∨ s=b) :
    independent (![1,0,1]:Sym) (![N 1 1,-N 0 1,N 0 0]:Sym) := by
  intro h
  have d:=congrFun h 1;have off:=congrFun h 0
  simp [normal,symbol,crossProduct] at d off
  have eq : N 0 0=N 1 1:=by linarith
  have zero : N 0 1=0:=by linarith
  have symm : N 1 0=N 0 1:=congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ=>M 0 1) sym
  obtain ⟨a,b,_,lt,roots⟩:=eig
  have single (s : ℝ) (hs : (N-s • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0) : s=N 1 1:=by
    simp [det_fin_two,one_apply,eq,zero,symm] at hs
    linarith
  exact lt.ne ((single a ((roots a).2 (Or.inl rfl))).trans (single b ((roots b).2 (Or.inr rfl))).symm)

/-- An affine radial component bounded by a constant times exp(l) on one inward
ray vanishes on that ray. The angular label is fixed throughout this inference. -/
theorem pole_affine_ray_zero (A B C b : ℝ) (bound : ∀ l : ℝ,l<b → |A*l+B|≤C*Real.exp l) :
    A=0 ∧ B=0 := by
  have tend : Tendsto (fun l : ℝ=>A*l+B) atBot (𝓝 0):=by
    apply squeeze_zero_norm' ((eventually_lt_atBot b).mono fun l hl=>bound l hl)
    simpa using Real.tendsto_exp_atBot.const_mul C
  exact (Phase.quadratic_atBot (a:=0) (b:=A) (c:=B) (by simpa using tend)).2

/-- Any C² closed form co-closed for the two constant elliptic symbols and
bounded in physical norm along each inward ray vanishes on the full lifted disk. -/
theorem pole_frozen_phase_zero (b : ℝ) (v : P→P) (a c : Sym)
    (ell : 0<a 0) (pos : 0<discr a) (ind : independent a c)
    (smooth : ∀ x∈poleLogDisk b,ContDiffAt ℝ 2 v x)
    (law : ∀ x∈poleLogDisk b,curl (phaseJac v x)=0 ∧ contraction a (phaseJac v x)=0 ∧ contraction c (phaseJac v x)=0)
    (bound : ∀ t : ℝ,∃ C : ℝ,∀ l : ℝ,l<b → ‖v ![l,t]‖≤C*Real.exp l) :
    ∀ x∈poleLogDisk b,v x=0 := by
  let p : P:=![b-1,0]
  have mem : p∈poleLogDisk b:=by change b-1<b;linarith
  obtain ⟨op,cv⟩:=pole_log_disk_open_convex b
  obtain ⟨s,H⟩:=frozen_affine _ op cv.isPreconnected p mem v _ _ ell pos ind smooth law
  let G:=normal a c
  obtain ⟨e,eq⟩:=Ericksen.Phase.translated_affine v p s G _ H
  intro x hx;obtain ⟨C,bd⟩:=bound (x 1)
  have ray (i : Fin 2) : ∃ A B : ℝ,∀ l : ℝ,l<b → v ![l,x 1] i=A*l+B:=by
    fin_cases i
    · refine ⟨s*G 0,s*G 1*x 1+e 0,?_⟩;intro l hl;rw [eq _ (show ![l,x 1]∈poleLogDisk b from hl)];simp [affinePhase];ring
    · refine ⟨s*G 1,s*G 2*x 1+e 1,?_⟩;intro l hl;rw [eq _ (show ![l,x 1]∈poleLogDisk b from hl)];simp [affinePhase];ring
  funext i;obtain ⟨A,B,rep⟩:=ray i
  obtain ⟨z,q⟩:=pole_affine_ray_zero A B C b (fun l h=>by rw [←rep l h];exact (norm_le_pi_norm _ i).trans (bd l h))
  have reading:=rep (x 0) hx
  have id : (![x 0,x 1] : P)=x:=by ext j;fin_cases j <;> rfl
  simpa [id,z,q] using reading

/-- The unit normalization of a limiting phase contradicts closedness and both
co-closure equations for the same Cartesian limit metrics of the pole-distance tangent. -/
theorem physical_pole_phase_exclusion (L : V→(Fin 3→V)) (metric : PhysicalPoleMetrics L)
    (b : ℝ) (v : P→P) (x : P) (inside : x∈poleLogDisk b) (unit : ‖v x‖=1)
    (sm : ∀ y∈poleLogDisk b,ContDiffAt ℝ 2 v y)
    (bound : ∀ t : ℝ,∃ C : ℝ,∀ l : ℝ,l<b → ‖v ![l,t]‖≤C*Real.exp l) :
    ¬∃ N : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ y : V,poleHorizontalMetric polePhysicalPose (Inv.inv (α:=Mat) (L y)) y=Real.exp (2*y 0) • N) ∧
      ∀ y∈poleLogDisk b,curl (phaseJac v y)=0 ∧ contraction (![1,0,1]:Sym) (phaseJac v y)=0 ∧
        contraction (![N 1 1,-N 0 1,N 0 0]:Sym) (phaseJac v y)=0 := by
  rintro ⟨N,read,law⟩
  obtain ⟨M,sym,_,eig,pair⟩:=metric
  have id : M=N:=by simpa using ((pair 0).2.2.symm.trans (read 0))
  subst N
  have vanish:=pole_frozen_phase_zero b v _ _ (by norm_num) (by change (0:ℝ)<1*1-0^2;norm_num) (pole_metric_symbols_independent M sym eig) sm law bound x inside
  rw [vanish,norm_zero] at unit;norm_num at unit

end
end Ericksen.Plane.Dilation
