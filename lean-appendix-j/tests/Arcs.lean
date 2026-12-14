import AppendixJ.ArcsFinish

open Ericksen.AppendixJ MvPolynomial Jet Section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

section
variable {s u : ℝ} {a : ℂ}

example (b : Collision.Place s u a) (i : Fin 21) :
    Collision.difference a (Axial.source i).index ∈ vars 17 ^ 2 ∧
    Axial.ambientRow s u a (Axial.source i).index - Collision.difference a (Axial.source i).index
      ∈ Axial.pivots s u a :=
  ArcJet.order_all b i

example (spec : Angle.Simple s u) (h : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) :
    ∃ H : Axial.PivotGraph s u a, H.tangent = Pivot.tangent s u a ∧
      (∀ i, ¬ ArcJet.outstanding i → Axial.Entry (Axial.extend H) i) ∧
      (∀ i, ArcJet.outstanding i → ArcJet.PlaneValues H (Axial.source i)) := by
  obtain ⟨H,e,r,p,_⟩ := ArcJet.on_one_graph spec h eq ua
  exact ⟨H,e,r,p⟩

example (spec : Angle.Simple s u) (h : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1)
    (H : Axial.PivotGraph s u a) (e : H.tangent = Pivot.tangent s u a)
    (r : ArcJet.OpenValues H) {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  ArcJet.local_bound spec h eq ua H e r inc hit

example (q : ∀ i, ArcJet.quadraticNeeded i → ArcJet.second (Axial.source i) = true)
    (c : ∀ i, ArcJet.outstanding i → ArcJet.Panels (Axial.source i)) : Axial.Task :=
  ArcJet.collision_task q c

end

#print axioms Ericksen.AppendixJ.ArcJet.pivots_checked
#print axioms Ericksen.AppendixJ.ArcJet.order_all
#print axioms Ericksen.AppendixJ.ArcJet.pieces_value
#print axioms Ericksen.AppendixJ.ArcJet.complete_indices
#print axioms Ericksen.AppendixJ.ArcJet.cubic_indices
#print axioms Ericksen.AppendixJ.ArcJet.quadratic_indices
#print axioms Ericksen.AppendixJ.ArcJet.completed
#print axioms Ericksen.AppendixJ.ArcJet.on_one_graph
#print axioms Ericksen.AppendixJ.ArcJet.by_pieces
#print axioms Ericksen.AppendixJ.ArcJet.local_bound
#print axioms Ericksen.AppendixJ.ArcJet.collision_task
