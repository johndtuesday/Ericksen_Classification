import Ericksen.PlaneSignBoundary

namespace Ericksen.Plane.Dilation
noncomputable section
open Set SignType MvPolynomial

/-- One real existential quantifier preserves finite polynomial sign
descriptions. This is the one-coordinate projection form of Tarski–Seidenberg. -/
def singleSignProjection : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : Set (Option ι→ℝ)),finiteSignDescription K →
    finiteSignDescription {u : ι→ℝ | ∃ t : ℝ,Option.elim' t u∈K}

/-- A single-variable elimination rule suffices for simultaneous existential
projection of every finite block. Its use is iterated once per coordinate. -/
theorem finite_block_sign_projection (one : singleSignProjection) {κ : Type} [Fintype κ] (n : ℕ)
    (K : Set (Fin n ⊕ κ→ℝ)) (desc : finiteSignDescription K) :
    finiteSignDescription {u : κ→ℝ | ∃ w : Fin n→ℝ,Sum.elim w u∈K} := by
  classical
  induction n generalizing κ with
  | zero=>
    let f (i : Fin 0⊕κ) : MvPolynomial κ ℝ:=Sum.elim Fin.elim0 X i
    apply finite_sign_congr _ (finite_sign_preimage f desc)
    intro u
    have eq (w : Fin 0→ℝ) : (fun i=>eval u (f i))=Sum.elim w u:=by
      funext i;cases i with
      | inl j=>exact j.elim0
      | inr j=>simp [f]
    exact ⟨fun h=>⟨Fin.elim0,eq _ ▸ h⟩,fun ⟨w,h⟩=>by change (fun i=>eval u (f i))∈K;rw [eq w];exact h⟩
  | succ n ih=>
    let f : Fin (n+1)⊕κ → MvPolynomial (Fin n⊕Option κ) ℝ :=
      Sum.elim (Fin.cases (X (.inr none)) (fun j=>X (.inl j))) (fun i=>X (.inr (some i)))
    let L : Set (Fin n⊕Option κ→ℝ):={z | (fun i=>eval z (f i))∈K}
    have rec:=ih L (finite_sign_preimage f desc)
    have project:=one _ rec
    apply finite_sign_congr _ project
    intro u
    have eq (w : Fin n→ℝ) (t : ℝ) :
        (fun i=>eval (Sum.elim w (Option.elim' t u)) (f i))=Sum.elim (Fin.cons t w) u:=by
      funext i;cases i with
      | inl j=>refine Fin.cases ?_ (fun j=>?_) j <;> simp [f,Option.elim']
      | inr j=>simp [f]
    constructor
    · rintro ⟨t,w,h⟩
      exact ⟨Fin.cons t w,eq w t ▸ h⟩
    · rintro ⟨w,h⟩
      refine ⟨w 0,Fin.tail w,?_⟩
      change (fun i=>eval _ (f i))∈K
      simpa only [eq,Fin.cons_self_tail] using (show Sum.elim w u∈K from h)

/-- Polynomial images into the plane admit finite sign descriptions assuming
only one-real-variable projection. The graph is cut out by two explicit equations. -/
theorem polynomial_pair_sign_image (one : singleSignProjection) {ι : Type} [Fintype ι]
    {K : Set (ι→ℝ)} (desc : finiteSignDescription K) (P Q : MvPolynomial ι ℝ) :
    finiteSignDescription {u : Fin 2→ℝ | ∃ x∈K,eval x P=u 0 ∧ eval x Q=u 1} := by
  classical
  let e:=Fintype.equivFin ι
  let f : ι→MvPolynomial (Fin (Fintype.card ι)⊕Fin 2) ℝ:=fun i=>X (.inl (e i))
  let p:=bind₁ f P-X (.inr 0)
  let q:=bind₁ f Q-X (.inr 1)
  let graph:= {z | (fun i=>eval z (f i))∈K} ∩ {z | (∀ F∈({p,q}:Finset _),eval z F=0) ∧ 0≤eval z 0}
  have descG : finiteSignDescription graph:=
    finite_sign_inter (finite_sign_preimage f desc) (basic_closed_finite_signs {p,q} 0)
  apply finite_sign_congr _ (finite_block_sign_projection one _ graph descG)
  intro u
  have evaluate (w : Fin (Fintype.card ι)→ℝ) : Sum.elim w u∈graph ↔
      (w ∘ e)∈K ∧ eval (w ∘ e) P=u 0 ∧ eval (w ∘ e) Q=u 1 := by
    have sub (H : MvPolynomial ι ℝ) : eval (Sum.elim w u) (bind₁ f H)=eval (w ∘ e) H:=by
      change aeval _ (bind₁ f H)=aeval _ H
      rw [aeval_bind₁]
      congr 2
      funext i;simp [f]
    simp [graph,p,q,sub,f,Function.comp_def,sub_eq_zero]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,(evaluate w).mp hw⟩
  · rintro ⟨x,hx,px,qx⟩
    refine ⟨x ∘ e.symm,(evaluate _).mpr ?_⟩
    simpa [Function.comp_def] using And.intro hx (And.intro px qx)

/-- The full compact basic-closed power principle in Stage 9 follows from
one-dimensional existential elimination. The rest is proved here over the reals. -/
theorem compact_power_of_single_projection (one : singleSignProjection) : compactBasicClosedPower := by
  intro ι _ K eqs g P Q compact explicit signs
  let f : (ι→ℝ)→ℝ×ℝ:=fun x=>(eval x P,eval x Q)
  have ct (p : MvPolynomial ι ℝ) : Continuous fun x : ι→ℝ=>eval x p:=by
    induction p using MvPolynomial.induction_on with
    | C a=>simpa using (continuous_const : Continuous (fun _ : ι→ℝ=>a))
    | add p q hp hq=>simpa using hp.add hq
    | mul_X p i hp=>simpa using hp.mul (continuous_apply i)
  have desc:=polynomial_pair_sign_image one (finite_sign_congr (fun x=>(explicit x).symm) (basic_closed_finite_signs eqs g)) P Q
  have desc' : finiteSignDescription {u : Fin 2→ℝ | (u 0,u 1)∈f '' K}:=by
    apply finite_sign_congr _ desc
    intro u;constructor
    · rintro ⟨x,hx,hp,hq⟩;exact ⟨x,hx,Prod.ext hp hq⟩
    · rintro ⟨x,hx,e⟩;exact ⟨x,hx,congrArg Prod.fst e,congrArg Prod.snd e⟩
  obtain ⟨C,pc,n,pn,pow⟩:=compact_sign_plane_power (compact.image ((ct P).prodMk (ct Q)))
    (by rintro _ ⟨x,hx,rfl⟩;exact signs x hx) desc'
  exact ⟨C,pc,n,pn,fun x hx=>pow _ ⟨x,hx,rfl⟩⟩

end
end Ericksen.Plane.Dilation
