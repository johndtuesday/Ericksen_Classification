import Ericksen.NonremovablePoleAlignment

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Compatibility MvPolynomial Set

private def sparseFunctional {n} (a : Row n) : Vec n →ₗ[ℝ] ℝ :=
  match a with
  | [] => 0
  | (i,c)::t => c • LinearMap.proj i + sparseFunctional t

private theorem sparse_apply {n} (a : Row n) (v : Vec n) : sparseFunctional a v=row a v := by
  induction a with
  | nil => rfl
  | cons h t ih => rcases h with ⟨i,c⟩;exact congrArg (c*v i+·) ih

/-- The 21 first equations augmented by the six selected free readings form an
isomorphism. Every prescribed right-hand side and every choice of free values are attained. -/
theorem first_solver_section (d : V) (sp : Spectrum d) (r : Vec 21) (q : Vec 6) :
    firstRows d (firstSolve d r q)=r ∧ (fun j=>firstSolve d r q (qSlot j))=q := by
  let L : Vec 27 →ₗ[ℝ] Vec 21 × Vec 6 :=
    (LinearMap.pi fun j=>sparseFunctional (aRow d j)).prod (LinearMap.pi fun j=>LinearMap.proj (qSlot j))
  have eq (v : Vec 27) : L v=(firstRows d v,fun j=>v (qSlot j)):=by
    apply Prod.ext
    · funext j;exact sparse_apply _ _
    · rfl
  have inj : Function.Injective L:=by
    intro x y h
    have key:=congrArg (fun z : Vec 21 × Vec 6=>firstSolve d z.1 z.2) h
    simpa only [eq,first_recovery d sp] using key
  have dim : Module.finrank ℝ (Vec 27)=Module.finrank ℝ (Vec 21 × Vec 6):=by simp
  obtain ⟨v,h⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj (r,q)
  rw [eq] at h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change firstRows d v=r at h1
  change (fun j=>v (qSlot j))=q at h2
  rw [←h1,←h2,first_recovery d sp]
  exact ⟨rfl,rfl⟩

/-- The direction-major first derivatives of the nine brackets, read directly
from the polynomial determining fields at an arbitrary 17-slot state. -/
def algebraicBracketJet (d : V) (s : Vec 17) (p : Fin 27) : ℝ :=
  let ij:=unpack (m:=3) (n:=9) p
  determining d ij.1 s (into17 (into15 ij.2))

/-- Its 27 entries are exactly the first solver applied to the evaluated geometric
right-hand sides and the six stored free slots. -/
theorem algebraicBracketJet_eq (d : V) (s : Vec 17) :
    algebraicBracketJet d s=firstSolve d (fun j=>eval (brackets s) (geometricRhs d j)) (secondBlock s) := by
  funext p
  simp only [algebraicBracketJet,determining,circuit,into17,Fin.append_left,lowField,into15,idx_unpack,Ypoly,firstPart,firstSolve,map_add,eval_rename,eval_row,eval_X]
  rfl

/-- All 21 raw Jacobi, flatness and force equations hold on every algebraic state
with an admissible spectrum, including states with singular compatibility locus. -/
theorem algebraic_jet_equations (d : V) (sp : Spectrum d) (s : Vec 17) :
    principal d (algebraicBracketJet d s)=fun j=>eval (brackets s) (geometricRhs d j) := by
  rw [principal_eq d sp,algebraicBracketJet_eq]
  exact (first_solver_section d sp _ _).1

/-- Both levels of selected readings reproduce the stored six and two slots without
requiring that the state was obtained from a physical germ. -/
theorem algebraic_selected_jets (d : V) (sp : Spectrum d) (s : Vec 17) :
    selectedRotationJets d s := by
  constructor
  · intro j
    change algebraicBracketJet d s (qSlot j)=_
    rw [algebraicBracketJet_eq]
    exact congrFun (first_solver_section d sp _ _).2 j
  · intro j
    simp only [determining,circuit,into17,Fin.append_left,lowField,qIndex,Fin.append_right,idx_unpack]
    fin_cases j <;> simp +decide [Epoly,tSlot,tRight,zRow,row,thirdBlock,idx,unpack]

end
end Ericksen.Plane.Dilation
