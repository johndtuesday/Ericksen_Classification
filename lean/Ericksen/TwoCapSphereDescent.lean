import Ericksen.AngularCapReturn

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Metric
local notation "𝕊" => {x : V // dot x x=1}
variable {E : Type*} [TopologicalSpace E]

/-- Caps at both poles descend the entire unwrapped lift to a continuous section of the
Cartesian sphere. The descended value agrees with every original lifted longitude. -/
theorem two_caps_descend (p : E → 𝕊) (loc : IsLocalHomeomorph p) (sep : IsSeparatedMap p)
    (U : Mat) (ort : U.transpose*U=1) (S : C(shellStrip,E))
    (track : ∀ z,p (S z)=angularSphereMap U ort z.val)
    (caps : ∀ e : ℝ,e=0 ∨ e=Real.pi → angularCapSection p U ort e S) :
    ∃ g : C(𝕊,E),(∀ x,p (g x)=x) ∧ ∀ z : shellStrip,g (angularSphereMap U ort z.val)=S z := by
  classical
  let A:=angularSphereMap U ort
  let o (e : ℝ):=A (e,0)
  have cover (e : ℝ) (pole : e=0 ∨ e=Real.pi) := caps e pole
  choose δ r P pd pr ct right agree using cover
  let pole (e : ℝ) := e=0 ∨ e=Real.pi
  let g (x : 𝕊) : E := if h : ∃ z : shellStrip,A z.val=x then S h.choose else
    if x=o 0 then P 0 (Or.inl rfl) x else P Real.pi (Or.inr rfl) x
  have onStrip (z : shellStrip) : g (A z.val)=S z := by
    have h : ∃ a : shellStrip,A a.val=A z.val:=⟨z,rfl⟩
    simp only [g,dif_pos h]
    exact one_cap_identifies_fibers p loc sep U ort S track (Or.inl rfl) (caps 0 (Or.inl rfl)) h.choose_spec
  have noInterior (e) (he : pole e) : ¬∃ z : shellStrip,A z.val=o e := by
    rintro ⟨z,h⟩
    have closed : e∈Icc 0 Real.pi:=by rcases he with rfl|rfl; exacts [⟨le_rfl,Real.pi_pos.le⟩,⟨Real.pi_pos.le,le_rfl⟩]
    have lat:=(angular_sphere_fiber U ort ⟨z.property.1.1.le,z.property.1.2.le⟩ (b:=(e,0)) closed h).1
    rcases he with rfl|rfl
    · exact z.property.1.1.ne' lat
    · exact z.property.1.2.ne lat
  have distinct : o Real.pi≠o 0 := by
    intro h
    exact Real.pi_pos.ne' ((angular_sphere_fiber U ort (a:=(Real.pi,0)) (b:=(0,0)) ⟨Real.pi_pos.le,le_rfl⟩ ⟨le_rfl,Real.pi_pos.le⟩ h).1)
  have atPole (e) (he : pole e) : g (o e)=P e he (o e) := by
    simp only [g,dif_neg (noInterior e he)]
    rcases he with rfl|rfl <;> simp [distinct]
  let F (z : sphereWorkDomain):=A z.val
  have quotient := closed_angular_sphere_quotient U ort
  have bounds (z : sphereWorkDomain) : z.val.1∈Icc 0 Real.pi:=⟨z.property.1.1,z.property.2.1⟩
  have cases_ (z : sphereWorkDomain) : z.val.1∈Ioo 0 Real.pi ∨ pole z.val.1 := by
    rcases (bounds z).1.eq_or_lt with h|h
    · exact Or.inr (Or.inl h.symm)
    rcases (bounds z).2.eq_or_lt with k|k
    · exact Or.inr (Or.inr k)
    exact Or.inl ⟨h,k⟩
  have fp (z : sphereWorkDomain) (hz : pole z.val.1) : F z=o z.val.1 := angular_sphere_pole U ort hz _
  have cF : Continuous F := A.continuous.comp continuous_subtype_val
  have height : Continuous (fun z : sphereWorkDomain=>z.val.1) := continuous_fst.comp continuous_subtype_val
  have continuousG : Continuous (g ∘ F) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases cases_ z with inside|hz
    · let W : Set sphereWorkDomain := {v | v.val.1∈Ioo 0 Real.pi}
      have op : IsOpen W := isOpen_Ioo.preimage height
      let read (v : W) : shellStrip := ⟨v.val.val,v.property,mem_univ _⟩
      have c : Continuous read := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have eq : (fun v : W=>(g ∘ F) v.val)=fun v=>S (read v) := funext fun v=>onStrip (read v)
      have localCont : ContinuousOn (g ∘ F) W := by
        apply continuousOn_iff_continuous_restrict.mpr
        change Continuous (fun v : W=>(g ∘ F) v.val)
        rw [eq];exact S.continuous.comp c
      exact localCont.continuousAt (op.mem_nhds inside)
    · let e:=z.val.1
      have fz : F z=o e:=fp z hz
      have near : ∀ᶠ v : sphereWorkDomain in 𝓝 z,|v.val.1-e|<min (δ e hz) Real.pi :=
        (height.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const (by simp [e,pd e hz,Real.pi_pos])
      have same : g ∘ F =ᶠ[𝓝 z] P e hz ∘ F := by
        filter_upwards [near] with v small
        rcases cases_ v with hv|hv
        · let b : shellStrip:=⟨v.val,hv,mem_univ _⟩
          exact (onStrip b).trans (agree e hz b (small.trans_le (min_le_left ..))).2
        · have close : |v.val.1-e|<Real.pi:=small.trans_le (min_le_right ..)
          have samePole : v.val.1=e := by rcases hv with h|h <;> rcases hz with k|k <;> simp_all [e,abs_of_pos Real.pi_pos]
          have fe : F v=o e:=(fp v hv).trans (congrArg o samePole)
          change g (F v)=P e hz (F v)
          rw [fe,atPole]
      have inBall : F z∈ball (o e) (r e hz):=fz ▸ mem_ball_self (pr e hz)
      exact (((ct e hz).continuousAt (isOpen_ball.mem_nhds inBall)).comp cF.continuousAt).congr same.symm
  refine ⟨⟨g,quotient.continuous_iff.mpr continuousG⟩,?_,onStrip⟩
  intro x
  obtain ⟨z,rfl⟩:=quotient.surjective x
  change p (g (F z))=F z
  rcases cases_ z with inside|hz
  · let b : shellStrip:=⟨z.val,inside,mem_univ _⟩
    exact (congrArg p (onStrip b)).trans (track b)
  · rw [fp z hz,atPole _ hz]
    exact right _ hz _ (mem_ball_self (pr _ hz))
end
end Ericksen.Plane.Dilation
