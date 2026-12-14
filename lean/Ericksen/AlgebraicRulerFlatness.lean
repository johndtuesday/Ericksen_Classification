import Ericksen.AlgebraicCurvatureSymmetry

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Compatibility MvPolynomial

/-- One evaluated vector equation gives the geometric rows at an arbitrary state. -/
theorem algebraic_geometric_rows (d : V) (sp : Spectrum d) (s : Vec 17) :
    principal d (algebraicBracketJet d s)=fibreGeometry d (brackets s) := by
  rw [algebraic_jet_equations d sp];funext j
  exact fibre_geometry_correct d (brackets s) j

/-- The Jacobi discrepancy in the independent triple is zero for every output slot. -/
theorem algebraic_jet_jacobi (d : V) (sp : Spectrum d) (s : Vec 17) (l : Fin 3) :
    readingJacobi (brackets s) (algebraicBracketJet d s) 0 1 2 l=0 := by
  have h:=congrFun (algebraic_geometric_rows d sp s) (Fin.castAdd 18 l)
  simp only [principal,fibreGeometry,orderRows,Fin.append_left] at h
  exact add_eq_zero_iff_eq_neg.mpr h

/-- The six selected curvature equations in each of the two rulers are exactly
the six slots used in Appendix G. -/
theorem algebraic_six_curvatures (d : V) (sp : Spectrum d) (s : Vec 17) (w : V)
    (hw : w=(fun _=>1) ∨ w=d) (q : Fin 6) :
    let (i,j,k,l):=curvatureSlots q
    curvature w (brackets s) (algebraicBracketJet d s) i j k l=0 := by
  rcases hw with hw|hw
  · rw [hw]
    have h:=congrFun (algebraic_geometric_rows d sp s) (Fin.natAdd 3 (Fin.castAdd 12 q))
    simp only [principal,fibreGeometry,orderRows,Fin.append_right,Fin.append_left] at h
    generalize curvatureSlots q=t at h ⊢
    obtain ⟨i,j,k,l⟩:=t
    exact add_eq_zero_iff_eq_neg.mpr h
  · rw [hw]
    have h:=congrFun (algebraic_geometric_rows d sp s) (Fin.natAdd 3 (Fin.natAdd 6 (Fin.castAdd 6 q)))
    simp only [principal,fibreGeometry,orderRows,Fin.append_right,Fin.append_left] at h
    generalize curvatureSlots q=t at h ⊢
    obtain ⟨i,j,k,l⟩:=t
    exact add_eq_zero_iff_eq_neg.mpr h

/-- All six independent force-curl equations at the recovered jet, with the
moving-frame bracket term kept on the right. -/
theorem algebraic_force_curls (d : V) (sp : Spectrum d) (s : Vec 17) (a : Fin 2) (p : Fin 3) :
    let v:=algebraicBracketJet d s
    force (fun n=>v (idx (lo p) n)) a (hi p)-force (fun n=>v (idx (hi p) n)) a (lo p)=
      ∑ m,Frame.coeff (brackets s) (lo p) (hi p) m*force (brackets s) a m := by
  have h:=congrFun (algebraic_geometric_rows d sp s)
    (Fin.natAdd 3 (Fin.natAdd 6 (Fin.natAdd 6 (idx a p))))
  simpa only [principal,fibreGeometry,orderRows,Fin.append_right,unpack_idx] using h

/-- A real alternating three-by-three array vanishes once the three ordered pair entries vanish. -/
theorem alternating_three_pairs (f : Fin 3 → Fin 3 → ℝ) (sk : ∀ i j,f i j= -f j i)
    (a : f 0 1=0) (b : f 0 2=0) (c : f 1 2=0) (i j : Fin 3) : f i j=0 := by
  have diag (i) : f i i=0:=by linarith only [sk i i]
  fin_cases i <;> fin_cases j <;> first | exact diag _ | assumption | (rw [sk];simp [a,b,c])

/-- In three dimensions the two alternating pairs, three cyclic identities and
the six displayed slots suffice for the entire lowered curvature tensor. -/
theorem curvature_from_six (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (first : ∀ i j k l,R i j k l= -R j i k l) (last : ∀ i j k l,R i j k l= -R i j l k)
    (cyc : ∀ l,R 0 1 2 l+R 1 2 0 l+R 2 0 1 l=0)
    (six : ∀ q : Fin 6,let (i,j,k,l):=curvatureSlots q;R i j k l=0) :
    ∀ i j k l,R i j k l=0 := by
  have diag (i j k) : R i j k k=0:=by linarith only [last i j k k]
  have a0 : R 0 1 1 0=0:=six 0
  have a1 : R 0 2 2 0=0:=six 1
  have a2 : R 1 2 2 1=0:=six 2
  have a3 : R 0 1 2 0=0:=six 3
  have a4 : R 0 1 2 1=0:=six 4
  have a5 : R 0 2 1 2=0:=six 5
  have row01:=alternating_three_pairs (R 0 1) (last 0 1) (by linarith only [last 0 1 0 1,a0])
    (by linarith only [last 0 1 0 2,a3]) (by linarith only [last 0 1 1 2,a4])
  have row02:=alternating_three_pairs (R 0 2) (last 0 2)
    (by linarith only [cyc 0,a3,diag 1 2 0,first 2 0 1 0,last 0 2 1 0])
    (by linarith only [last 0 2 0 2,a1]) a5
  have row12:=alternating_three_pairs (R 1 2) (last 1 2)
    (by linarith only [cyc 1,a4,diag 2 0 1])
    (by linarith only [cyc 2,diag 0 1 2,first 2 0 1 2,a5])
    (by linarith only [last 1 2 1 2,a2])
  intro i j k l
  exact alternating_three_pairs (fun a b=>R a b k l) (fun a b=>first a b k l)
    (row01 k l) (row02 k l) (row12 k l) i j

/-- Both full curvature tensors vanish at the recovered jet, for every 17-slot
state and admissible spectrum, without any state-locus smoothness assumption. -/
theorem algebraic_ruler_flatness (d : V) (sp : Spectrum d) (s : Vec 17) (w : V)
    (hw : w=(fun _=>1) ∨ w=d) (i j k l : Fin 3) :
    curvature w (brackets s) (algebraicBracketJet d s) i j k l=0 := by
  have unit (i : Fin 3) : w i≠0:=by rcases hw with rfl|rfl;exact one_ne_zero;fin_cases i <;> first | exact sp.unit0 | exact sp.unit1 | exact sp.unit2
  let R:=fun i j k l=>w l*curvature w (brackets s) (algebraicBracketJet d s) i j k l
  have z:=curvature_from_six R (fun i j k l=>by
    dsimp only [R];rw [reading_curvature_first w _ _ i j k l,mul_neg])
    (reading_curvature_last w unit _ _) (fun l=>by
      dsimp only [R];rw [←mul_add,←mul_add,reading_curvature_cyclic w unit,algebraic_jet_jacobi d sp,mul_zero])
    (fun q=>by
      have h:=algebraic_six_curvatures d sp s w hw q
      generalize curvatureSlots q=t at h ⊢
      obtain ⟨a,b,c,e⟩:=t
      exact mul_eq_zero_of_right _ h)
  exact (mul_eq_zero.mp (z i j k l)).resolve_left (unit l)

end
end Ericksen.Plane.Dilation
