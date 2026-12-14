import Ericksen.PrincipalWorkSystem
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Row of the dual connection transport (S2) for the raised axial
readings. Its diagonal row uses the ratios of inverse weights. -/
def netSpinRate (t : V) (u : Fin 3 → Fin 3 → ℝ) (s : V) (i l : Fin 3) :=
  if l=i then -(∑ a,if a=i then 0 else t a/t i*u a i*s a) else u l i*s i

/-- A cyclic spin reading as a linear functional of the six works. -/
def netWorkSpin (t : V) (u : Fin 3 → Fin 3 → ℝ) (l : Fin 3) :=
  t (l+1)*u (l+1) (l+2)-t (l+2)*u (l+2) (l+1)

/-- Physical work entries are differentiable wherever the log lengths are
smooth and the field is differentiable. -/
theorem net_similarity_work_differentiable {L : Fin 3 → V → ℝ} {X : V → V} {y : V}
    (reg : ∀ a,ContDiffAt ℝ ∞ (L a) y) (dx : DifferentiableAt ℝ X y) (i j : Fin 3) :
    DifferentiableAt ℝ (netSimilarityWork L X i j) y := by
  have bend : ContDiffAt ℝ ∞ (netD L i (L j)) y := by
    rw [funext (netD_eq L i (L j))];exact (reg i).neg.exp.mul (pd_smooth (reg j) i)
  exact (bend.differentiableAt (by decide)).mul (((reg j).exp.differentiableAt (by decide)).mul (differentiableAt_pi.mp dx j))

/-- Differentiation of a spin reading commutes with its fixed linear work
readout. Nondegeneracy of the inverse weights identifies the connection. -/
theorem net_spin_reading_derivative {t : V} (nz : ∀ i,t i≠0) {L : Fin 3 → V → ℝ} {X : V → V} {y : V}
    (reg : ∀ a,ContDiffAt ℝ ∞ (L a) y) (dx : DifferentiableAt ℝ X y) (Z : V → V) (l : Fin 3) :
    along Z (netSpinReading t L X l) y =
      netWorkSpin t (fun a b=>along Z (netSimilarityWork L X a b) y) l := by
  have eq : netSpinReading t L X l = fun v=>netWorkSpin t (fun a b=>netSimilarityWork L X a b v) l :=
    funext fun v=>(net_spin_work_readings nz L X l v).2
  have df:=net_similarity_work_differentiable reg dx
  rw [eq]
  simp only [along,netWorkSpin,fderiv_sub ((df _ _).const_mul _) ((df _ _).const_mul _),
    fderiv_const_mul (df _ _),ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The cyclic spin rows follow algebraically from the work direction
laws for the two rulers, for each of the three component flows. -/
theorem net_work_spin_transport {t : V} (nz : ∀ i,t i≠0) (inj : Function.Injective t)
    (u : Fin 3 → Fin 3 → ℝ) (D : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (law : ∀ a b k : Fin 3,a≠b → k≠a → k≠b →
      D k a b=u k b*u a k ∧ D a a b=netWorkFactor t a b k*u k a*u k b ∧
      D b a b= -D a a b-D k a b) (i l : Fin 3) :
    netWorkSpin (fun _=>1) (D i) l=netSpinRate (fun _=>1) u (netWorkSpin (fun _=>1) u) i l ∧
    netWorkSpin t (D i) l=netSpinRate t u (netWorkSpin t u) i l := by
  have h01:=law 0 1 2 (by decide) (by decide) (by decide)
  have g01:=sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠1))
  have h02:=law 0 2 1 (by decide) (by decide) (by decide)
  have g02:=sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠2))
  have h10:=law 1 0 2 (by decide) (by decide) (by decide)
  have g10:=sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠0))
  have h12:=law 1 2 0 (by decide) (by decide) (by decide)
  have g12:=sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠2))
  have h20:=law 2 0 1 (by decide) (by decide) (by decide)
  have g20:=sub_ne_zero.mpr (inj.ne (by decide : (2:Fin 3)≠0))
  have h21:=law 2 1 0 (by decide) (by decide) (by decide)
  have g21:=sub_ne_zero.mpr (inj.ne (by decide : (2:Fin 3)≠1))
  fin_cases i <;> fin_cases l
  · have goal : (D 0 1 2-D 0 2 1) = -(u 1 0*(u 2 0-u 0 2)+u 2 0*(u 0 1-u 1 0)) ∧ (t 1*D 0 1 2-t 2*D 0 2 1) = -(t 1/t 0*u 1 0*(t 2*u 2 0-t 0*u 0 2)+t 2/t 0*u 2 0*(t 0*u 0 1-t 1*u 1 0)) := by
      simp only [h12.2.2,h12.2.1,h12.1,h21.2.2,h21.2.1,h21.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 0 2 0-D 0 0 2) = u 1 0*(u 1 2-u 2 1) ∧ (t 2*D 0 2 0-t 0*D 0 0 2) = u 1 0*(t 1*u 1 2-t 2*u 2 1) := by
      simp only [h20.2.2,h20.2.1,h20.1,h02.2.2,h02.2.1,h02.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 0 0 1-D 0 1 0) = u 2 0*(u 1 2-u 2 1) ∧ (t 0*D 0 0 1-t 1*D 0 1 0) = u 2 0*(t 1*u 1 2-t 2*u 2 1) := by
      simp only [h01.2.2,h01.2.1,h01.1,h10.2.2,h10.2.1,h10.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 1 1 2-D 1 2 1) = u 0 1*(u 2 0-u 0 2) ∧ (t 1*D 1 1 2-t 2*D 1 2 1) = u 0 1*(t 2*u 2 0-t 0*u 0 2) := by
      simp only [h12.2.2,h12.2.1,h12.1,h21.2.2,h21.2.1,h21.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 1 2 0-D 1 0 2) = -(u 0 1*(u 1 2-u 2 1)+u 2 1*(u 0 1-u 1 0)) ∧ (t 2*D 1 2 0-t 0*D 1 0 2) = -(t 0/t 1*u 0 1*(t 1*u 1 2-t 2*u 2 1)+t 2/t 1*u 2 1*(t 0*u 0 1-t 1*u 1 0)) := by
      simp only [h20.2.2,h20.2.1,h20.1,h02.2.2,h02.2.1,h02.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 1 0 1-D 1 1 0) = u 2 1*(u 2 0-u 0 2) ∧ (t 0*D 1 0 1-t 1*D 1 1 0) = u 2 1*(t 2*u 2 0-t 0*u 0 2) := by
      simp only [h01.2.2,h01.2.1,h01.1,h10.2.2,h10.2.1,h10.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 2 1 2-D 2 2 1) = u 0 2*(u 0 1-u 1 0) ∧ (t 1*D 2 1 2-t 2*D 2 2 1) = u 0 2*(t 0*u 0 1-t 1*u 1 0) := by
      simp only [h12.2.2,h12.2.1,h12.1,h21.2.2,h21.2.1,h21.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 2 2 0-D 2 0 2) = u 1 2*(u 0 1-u 1 0) ∧ (t 2*D 2 2 0-t 0*D 2 0 2) = u 1 2*(t 0*u 0 1-t 1*u 1 0) := by
      simp only [h20.2.2,h20.2.1,h20.1,h02.2.2,h02.2.1,h02.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal
  · have goal : (D 2 0 1-D 2 1 0) = -(u 0 2*(u 1 2-u 2 1)+u 1 2*(u 2 0-u 0 2)) ∧ (t 0*D 2 0 1-t 1*D 2 1 0) = -(t 0/t 2*u 0 2*(t 1*u 1 2-t 2*u 2 1)+t 1/t 2*u 1 2*(t 2*u 2 0-t 0*u 0 2)) := by
      simp only [h01.2.2,h01.2.1,h01.1,h10.2.2,h10.2.1,h10.1,netWorkFactor]
      constructor <;> field_simp [nz,g01, g02, g10, g12, g20, g21] <;> ring
    simpa [netWorkSpin,netSpinRate,Fin.sum_univ_three,show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide] using goal

/-- Every physical component field obeys both spin transport equations (S2).
The spin readings are the raised cyclic Koszul entries along X. -/
theorem physical_similarity_spin_transport {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i l,∀ t : V,t=(fun _=>1) ∨ t=d →
      along (netComponentField X i) (netSpinReading t L X l) y =
        netSpinRate t (fun a b=>netSimilarityWork L X a b y) (fun k=>netSpinReading t L X k y) i l := by
  filter_upwards [net.2.2.2,law,physical_work_directions pos inj net law] with y h rate dirs
  intro i l t ht
  have z : ∀ a,t a≠0 := by rcases ht with rfl|rfl; exact fun _=>one_ne_zero;exact fun a=>(pos a).ne'
  have spin := net_work_spin_transport (fun a=>(pos a).ne') inj _ _ dirs i l
  rw [net_spin_reading_derivative z h.1 rate.1]
  have read : (fun k=>netSpinReading t L X k y)=netWorkSpin t (fun a b=>netSimilarityWork L X a b y) :=
    funext fun k=>(net_spin_work_readings z L X k y).2
  rw [read]
  rcases ht with rfl|rfl
  · exact spin.1
  · exact spin.2
end
end Ericksen.OneTwist
