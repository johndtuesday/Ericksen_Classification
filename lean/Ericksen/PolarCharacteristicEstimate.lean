import Ericksen.PolarCurrentEquations
import Ericksen.PolarDampedRays
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame
open scoped ComplexConjugate

/-- The real characteristic system controls both currents on every closed
left half-plane. The first damped ODE follows a radial ray, and the second
follows a diagonal on the full real angular cover. -/
theorem pole_characteristic_bound {A B : P → ℝ} {L M R : ℝ} (pR : 0≤R)
    (reg : ∀ p : P,p 0≤L → DifferentiableAt ℝ A p ∧ DifferentiableAt ℝ B p)
    (bd : ∀ p : P,p 0≤L → |A p|≤M ∧ |B p|≤M)
    (closed : ∀ p : P,p 0≤L → dir (basisVector 0) B p=dir (basisVector 1) A p)
    (laws : ∀ p : P,p 0≤L →
      |dir (basisVector 0) B p+B p|≤R ∧ |dir (basisVector 0) A p-dir (basisVector 1) B p+2*A p|≤R) :
    ∀ p : P,p 0≤L → |A p|+|B p|≤4*R := by
  have repr (p : P) : (![p 0,p 1]:P)=p := by ext i;fin_cases i <;> rfl
  have angular (p : P) (hp : p 0≤L) : |B p|≤R := by
    have h:=pole_damped_ray_bound (k:=1) (v:=fun t => B ![t,p 1]) (by norm_num) (L:=p 0)
      (fun t ht => pole_radial_ray_current (reg _ (ht.trans hp)).2)
      (fun t ht => (bd _ (ht.trans hp)).2) (R:=R)
      (fun t ht => by simpa using (laws ![t,p 1] (ht.trans hp)).1)
    simpa [repr] using h
  intro p hp
  let s:=p 1+p 0
  let q (t : ℝ) : P := ![t,s-t]
  have hit : q (p 0)=p := by simpa [q,s] using repr p
  let J (x : P) := A x+B x
  let V (t : ℝ) := dir (basisVector 0) J (q t)-dir (basisVector 1) J (q t)
  have derivative (t : ℝ) (ht : t≤p 0) : HasDerivAt (fun u => J (q u)) (V t) t :=
    pole_diagonal_ray_current ((reg _ (ht.trans hp)).1.add (reg _ (ht.trans hp)).2)
  have residual (t : ℝ) (ht : t≤p 0) : |V t+2*J (q t)|≤3*R := by
    have hq : q t 0≤L:=ht.trans hp
    have split (j : Fin 2) : dir (basisVector j) J (q t) =
        dir (basisVector j) A (q t)+dir (basisVector j) B (q t) := by
      simp [J,dir,fderiv_add (reg _ hq).1 (reg _ hq).2]
    have eq : V t+2*J (q t)=(dir (basisVector 0) A (q t)-dir (basisVector 1) B (q t)+2*A (q t))+2*B (q t) := by
      dsimp only [V,J];rw [split,split,closed _ hq];ring
    rw [eq]
    calc
      _ ≤ _ := abs_add_le .. 
      _ ≤ 3*R := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith [(laws _ hq).2,angular _ hq]
  have inj := pole_damped_ray_bound (k:=2) (by norm_num) derivative (M:=M+M)
    (fun t ht => (abs_add_le ..).trans (add_le_add (bd _ (ht.trans hp)).1 (bd _ (ht.trans hp)).2)) residual
  rw [hit] at inj
  have tri : |A p|≤|J p|+|B p| := by simpa [J] using abs_sub (A p+B p) (B p)
  linarith [angular p hp]

/-- For a unit angle the forcing and a current bound M give the two real
residual bounds with common constant R = forcing bound + 2M². -/
theorem pole_current_residual_bound {F : P → ℂ} {p : P} (reg : ContDiffAt ℝ 2 F p)
    (unit : ∀ᶠ y in 𝓝 p,‖F y‖=1) {M T : ℝ} (large : ‖fderiv ℝ F p‖≤M) (forcing : ‖poleLogForcing F p‖≤T) :
    let A:=poleAngleCurrent F 0
    let B:=poleAngleCurrent F 1
    |dir (basisVector 0) B p+B p|≤T+2*M^2 ∧ |dir (basisVector 0) A p-dir (basisVector 1) B p+2*A p|≤T+2*M^2 := by
  intro A B
  let Q:=conj (F p)*poleLogForcing F p
  have nQ : ‖Q‖≤T := by simpa [Q,norm_mul,unit.self_of_nhds] using forcing
  have qr:= (Complex.abs_re_le_norm Q).trans nQ
  have qi:= (Complex.abs_im_le_norm Q).trans nQ
  have pT: 0≤T := (norm_nonneg _).trans forcing
  have a : |A p|≤M := (pole_current_column_bound (reg.differentiableAt (by decide)) unit 0).2.trans large
  have b : |B p|≤M := (pole_current_column_bound (reg.differentiableAt (by decide)) unit 1).2.trans large
  have a2 : A p^2≤M^2 := sq_le_sq' (abs_le.mp a).1 (abs_le.mp a).2
  have b2 : B p^2≤M^2 := sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
  have ab : |A p*B p|≤M^2 := by rw [abs_mul,pow_two];exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  obtain ⟨re,im⟩:=pole_current_forcing_equations reg unit
  change Q.re = B p^2-A p^2+2*(dir (basisVector 0) B p+B p) at re
  change Q.im = 2*A p*B p+dir (basisVector 0) A p-dir (basisVector 1) B p+2*A p at im
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [(abs_le.mp qr).1,(abs_le.mp qr).2,(abs_le.mp qi).1,(abs_le.mp qi).2,
      (abs_le.mp ab).1,(abs_le.mp ab).2,sq_nonneg (A p),sq_nonneg (B p),sq_nonneg M]
end
end Ericksen.Plane.Dilation
