import Ericksen.FiniteFrameCover
import Ericksen.OrderedFrameSigns

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix unitInterval

/-- A locally continuous matrix reading in an ordered simple strain fibre
agrees near the comparison label with a single re-signing of the local frame. -/
theorem local_fixed_sign {X : Type*} [TopologicalSpace X] {x : X}
    {d : V} (inj : Function.Injective d) (B A Q : X → Mat)
    (a : ∀ᶠ y in 𝓝 x,OrientedReading d (B y) (A y))
    (q : ∀ᶠ y in 𝓝 x,OrientedReading d (B y) (Q y))
    (ca : ContinuousAt A x) (cq : ContinuousAt Q x) :
    ∃ s : FrameSign,Q=ᶠ[𝓝 x] fun y=>A y*signMatrix s.val := by
  classical
  let key (y : X):FrameSign:=if h : ∃ s : FrameSign,A y*signMatrix s.val=Q y then h.choose else Classical.ofNonempty
  have hit : ∀ᶠ y in 𝓝 x,Q y=A y*signMatrix (key y).val:=by
    filter_upwards [a,q] with y ay qy
    have ex:=(oriented_frame_orbit inj ay _).mp qy
    simp only [key,dif_pos ex]
    exact ex.choose_spec.symm
  have stable:=branch_index_stable (fun (j : FrameSign) y=>A y*signMatrix j.val) Q key
    (fun _=>ca.mul continuousAt_const) cq (sign_action_injective a.self_of_nhds.2.1) hit
  exact ⟨key x,hit.and stable |>.mono fun y hy=>hy.1.trans (by rw [hy.2])⟩

/-- Coincidence of signed readings at one label fixes that local branch on a
label neighborhood, including on a two-dimensional meridian. -/
theorem local_signed_identity {X : Type*} [TopologicalSpace X] {x : X}
    {d : V} (inj : Function.Injective d) (B A Q : X → Mat)
    (a : ∀ᶠ y in 𝓝 x,OrientedReading d (B y) (A y))
    (q : ∀ᶠ y in 𝓝 x,OrientedReading d (B y) (Q y))
    (ca : ContinuousAt A x) (cq : ContinuousAt Q x) (eq : Q x=A x) : Q=ᶠ[𝓝 x] A := by
  obtain ⟨s,h⟩:=local_fixed_sign inj B A Q a q ca cq
  have same : A x*signMatrix s.val=A x:=(h.self_of_nhds).symm.trans eq
  have mat:=congrArg (fun M : Mat=>(A x).transpose*M) same
  dsimp only at mat
  rw [←Matrix.mul_assoc,a.self_of_nhds.2.1,one_mul] at mat
  simpa [mat] using h

/-- A local oriented orthogonal diagonalizer at every label makes the space
of all oriented diagonalizers a covering, for the ordinary subspace topology. -/
theorem oriented_reading_cover {X : Type*} [TopologicalSpace X] {d : V} (inj : Function.Injective d)
    (B : X → Mat) (charts : ∀ x,∃ A : X → Mat,∀ᶠ y in 𝓝 x,
      ContinuousAt A y ∧ OrientedReading d (B y) (A y)) :
    IsCoveringMap (fun v : SheetSpace (fun x=>OrientedReading d (B x))=>v.val.1) := by
  intro x
  obtain ⟨A,near⟩:=charts x
  obtain ⟨U,good,op,base⟩:=mem_nhds_iff.mp near
  refine (finite_sheet_neighborhood (fun z=>OrientedReading d (B z)) U op base (fun (j : FrameSign) y=>A y*signMatrix j.val) ?_ ?_ ?_).to_isEvenlyCovered_preimage
  · intro j y hy
    exact ((good hy).1.mul continuousAt_const).continuousWithinAt
  · intro y hy
    exact sign_action_injective (good hy).2.2.1
  · intro y hy Q
    exact oriented_frame_orbit inj (good hy).2 Q

/-- Through every initial oriented frame on the exterior there is a globally
continuous choice of signed columns with the prescribed ordered spectrum. -/
theorem global_ordered_frame {r : ℝ} {d : V} (inj : Function.Injective d) (B : Domain r → Mat)
    (charts : ∀ x,∃ A : Domain r → Mat,∀ᶠ y in 𝓝 x,ContinuousAt A y ∧ OrientedReading d (B y) (A y))
    (b : Domain r) (A₀ : Mat) (start : OrientedReading d (B b) A₀) :
    ∃ A : C(Domain r,Mat),A b=A₀ ∧ ∀ u,OrientedReading d (B u) (A u) := by
  let R (u : Domain r):=OrientedReading d (B u)
  let p (v : SheetSpace R):=v.val.1
  let v₀ : SheetSpace R:=⟨(b,A₀),start⟩
  obtain ⟨S,hS,sec_,_⟩:=based_cover_section p (oriented_reading_cover inj B charts) b v₀ rfl
  let A : C(Domain r,Mat):=⟨fun u=>(S u).val.2,continuous_snd.comp (continuous_subtype_val.comp S.continuous)⟩
  refine ⟨A,congrArg (fun v : SheetSpace R=>v.val.2) hS,?_⟩
  intro u
  exact (congrArg (fun z=>R z (A u)) (sec_ u)).mp (S u).property

end
end Ericksen.Plane.ScrewExterior
