import Ericksen.FirstWorkAxisRows
import Ericksen.SecondWorkAxisRows
import Ericksen.ThirdWorkAxisRows
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Two incoming works at the same vertex vanish, in the paper's ordered
coordinates (a,b,c,d,e,f). -/
def incomingWorkFork (u : Vec 6) : Prop :=
  (u 2=0 ∧ u 4=0) ∨ (u 0=0 ∧ u 5=0) ∨ (u 1=0 ∧ u 3=0)

/-- Contact conditions on both inactive speeds and both printed fields
at a unit coordinate ray. -/
def workAxisContacts (q γ : ℝ) (u : Vec 6) (l : Fin 3) : Prop :=
  ∀ (r : Fin 2) (i : Fin 3),i≠l → (workJetVelocity q γ r (u,basisVector l)).2 i=0 ∧
    ((workJetAcceleration q γ r (u,basisVector l)).2 i=0 → (workJetThird q γ r (u,basisVector l)).2 i=0)

/-- At the first axis, the two cubic tests force an incoming fork for
every nonzero k, independently of the order of the spectrum. -/
theorem first_axis_contact_fork {q γ : ℝ} {u : Vec 6} (hk : q/(1-q)≠0)
    (rows : workAxisContacts q γ u 0) : incomingWorkFork u := by
  obtain ⟨av,bv⟩:=first_axis_velocities q γ u
  have a:=av.symm.trans (rows 0 1 (by decide)).1
  have b:=bv.symm.trans (rows 0 2 (by decide)).1
  by_cases d : u 3=0
  · exact Or.inr (Or.inr ⟨b,d⟩)
  by_cases f : u 5=0
  · exact Or.inr (Or.inl ⟨a,f⟩)
  obtain ⟨acc,third⟩:=first_axis_initial_contact q γ u a b
  have h:=third.symm.trans ((rows 1 2 (by decide)).2 acc)
  have e : u 4=0 := by simpa [d,hk,f] using h
  obtain ⟨acc',third'⟩:=first_axis_remaining_contact q γ u a b e
  have h':=third'.symm.trans ((rows 1 1 (by decide)).2 acc')
  exact Or.inl ⟨by simpa [hk,f] using h',e⟩

/-- At the second axis the first clock supplies both cubic tests directly. -/
theorem second_axis_contact_fork {q γ : ℝ} {u : Vec 6} (hj : 1-q≠0)
    (rows : workAxisContacts q γ u 1) : incomingWorkFork u := by
  obtain ⟨cv,dv⟩:=second_axis_velocities q γ u
  have c:=cv.symm.trans (rows 1 0 (by decide)).1
  have d:=dv.symm.trans (rows 1 2 (by decide)).1
  by_cases b : u 1=0
  · exact Or.inr (Or.inr ⟨b,d⟩)
  by_cases e : u 4=0
  · exact Or.inl ⟨c,e⟩
  obtain ⟨acc,third⟩:=second_axis_initial_contact q γ u c d
  have h:=third.symm.trans ((rows 0 2 (by decide)).2 acc)
  have f : u 5=0 := by simpa [b,e,hj] using h
  obtain ⟨acc',third'⟩:=second_axis_remaining_contact q γ u c d f
  have h':=third'.symm.trans ((rows 0 0 (by decide)).2 acc')
  exact Or.inr (Or.inl ⟨by simpa [e,hj] using h',f⟩)

/-- The third axis uses both printed velocity rows and two cubic tests
along the first clock, without a relabeling or a third flow assumption. -/
theorem third_axis_contact_fork {q γ : ℝ} {u : Vec 6} (hj : 1-q≠0)
    (rows : workAxisContacts q γ u 2) : incomingWorkFork u := by
  obtain ⟨ev,fv⟩:=third_axis_velocities q γ u
  have e:=neg_eq_zero.mp (ev.symm.trans (rows 0 0 (by decide)).1)
  have f:=neg_eq_zero.mp (fv.symm.trans (rows 1 1 (by decide)).1)
  by_cases a : u 0=0
  · exact Or.inr (Or.inl ⟨a,f⟩)
  by_cases c : u 2=0
  · exact Or.inl ⟨c,e⟩
  obtain ⟨acc,third⟩:=third_axis_initial_contact q γ u e f
  have h:=third.symm.trans ((rows 0 1 (by decide)).2 acc)
  have d : u 3=0 := by simpa [a,hj,c] using h
  obtain ⟨acc',third'⟩:=third_axis_remaining_contact q γ u e f d
  have h':=third'.symm.trans ((rows 0 0 (by decide)).2 acc')
  exact Or.inr (Or.inr ⟨by simpa [show q-1≠0 from fun h=>hj (by linarith),c] using h',d⟩)

/-- At any of the three coordinate axes, local two-sided nonnegativity
for both actual lifted clocks implies the projective boundary fork. -/
theorem work_axis_incoming_fork {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (u : Vec 6) (l : Fin 3)
    (nonneg : ∀ r : Fin 2,∀ᶠ t : ℝ in 𝓝 0,∀ i,0≤(workLiftFlow pos inj γ r (t,u,basisVector l)).2 i) :
    incomingWorkFork u := by
  have rows : workAxisContacts (netWorkLambda d) γ u l := fun r i h=>
    work_axis_contact_rows pos inj γ r (u,basisVector l) i (by simp [basisVector,h]) ((nonneg r).mono fun _ ht=>ht i)
  obtain ⟨_,hj,hk,_,_⟩:=net_work_gaps inj
  fin_cases l
  · exact first_axis_contact_fork hk rows
  · exact second_axis_contact_fork hj rows
  · exact third_axis_contact_fork hj rows
end
end Ericksen.OneTwist
