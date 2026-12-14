import Ericksen.PairedTranslationWorks
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- One nonzero off-diagonal work on the physical germ selects a
nontranslating generator on at least one of the specified entire developments. -/
theorem developed_killing_spin_at_work {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    {i j : Fin 3} (ne : i≠j) (work : netSimilarityWork L X i j F.base.coords≠0) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 0 i o)
    ∀ A B : V → V,(∀ z,AnalyticAt ℝ A z) → (∀ z,AnalyticAt ℝ B z) →
      A =ᶠ[𝓝 0] (placed F ∘ C) → B =ᶠ[𝓝 0] (placed J ∘ C) →
      ∃ r s : Generator 0,(r.rotation≠0 ∨ s.rotation≠0) ∧ ∀ z,
        fderiv ℝ A z (basisVector 2)=r.field (A z) ∧ fderiv ℝ B z (basisVector 2)=s.field (B z) := by
  intro o C A B a b ea eb
  obtain ⟨r,s,spin,hr,hs⟩:=physical_killing_spin_at_work inj net law ne work
  have cm:=material_cover_regular o (X o) (fun i=>netAxisRate L X 0 i o)
  have base:=cm.2 ▸ (cm.1 0).continuousAt.tendsto
  have clock:=physical_vertical_clock inj net law
  exact ⟨r,s,spin,fun z=>⟨global_developed_vertical_field F rfl r base cm.1 a ea clock hr z,
    global_developed_vertical_field J net.2.1.symm s base cm.1 b eb clock hs z⟩⟩

/-- The fully coupled, positive marked Killing case of §F.3.5.
The Euclidean generator choice is valid on every sheet of each fixed analytic development. -/
theorem nontranslating_killing_ruler {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (_pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 0 i o)
    ∀ A B : V → V,(∀ z,AnalyticAt ℝ A z) → (∀ z,AnalyticAt ℝ B z) →
      A =ᶠ[𝓝 0] (placed F ∘ C) → B =ᶠ[𝓝 0] (placed J ∘ C) →
      ∃ r s : Generator 0,(r.rotation≠0 ∨ s.rotation≠0) ∧ ∀ z,
        fderiv ℝ A z (basisVector 2)=r.field (A z) ∧ fderiv ℝ B z (basisVector 2)=s.field (B z) :=
  developed_killing_spin_at_work inj net law (i:=0) (j:=1) (by decide)
    (mul_ne_zero (coupled 0 1 (by decide)) (initial 1).ne')
end
end Ericksen.OneTwist
