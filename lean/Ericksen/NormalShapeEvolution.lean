import Ericksen.NormalShapeColumns
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- An entry of the mixed shape in the transported coordinate basis (input i, output a). -/
def shapeEntry (X N : V → V) (i a : Fin 3) (z : V) := shapeColumn X N i z a

private theorem metric_diff {X : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z) (i j : Fin 3) :
    DifferentiableAt ℝ (metricEntry X i j) z := by
  change DifferentiableAt ℝ (fun y=>∑ k : Fin 3,pd i X y k * pd j X y k) z
  apply DifferentiableAt.sum;intro k _
  exact (differentiableAt_pi.mp ((normal_pd_regular (k:=1) sx i).differentiableAt (by decide)) k).mul
    (differentiableAt_pi.mp ((normal_pd_regular (k:=1) sx j).differentiableAt (by decide)) k)

private theorem diff_two_products {a b g h : V → ℝ} {z : V} (da : DifferentiableAt ℝ a z)
    (db : DifferentiableAt ℝ b z) (dg : DifferentiableAt ℝ g z) (dh : DifferentiableAt ℝ h z) :
    pd 0 (fun y=>a y*g y+b y*h y) z =
      pd 0 a z*g z+a z*pd 0 g z+ (pd 0 b z*h z+b z*pd 0 h z) := by
  unfold pd
  rw [((da.hasFDerivAt.mul dg.hasFDerivAt).add (db.hasFDerivAt.mul dh.hasFDerivAt)).fderiv]
  simp [smul_eq_mul];ring

/-- Raising the first index differentiates the Gram as well as the second form.
This gives the negative mixed Riccati law in each of the four tangent entries. -/
theorem mixed_shape_riccati {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sn : ContDiffAt ℝ 2 N z) (dl : DifferentiableAt ℝ L z)
    (cx : normalChart X N L z) (imm : ∀ᶠ y in 𝓝 z, Function.Injective (fderiv ℝ X y))
    (rate : ∀ i j : Fin 3,i≠0 → j≠0 → pd 0 (leafII X N i j) z=L z*dot (pd i N z) (pd j N z))
    {i a : Fin 3} (hi : i≠0) (ha : a≠0) :
    pd 0 (shapeEntry X N i a) z =
      -L z*(shapeEntry X N i 1 z*shapeEntry X N 1 a z+shapeEntry X N i 2 z*shapeEntry X N 2 a z) := by
  let S:=shapeEntry X N
  let g:=metricEntry X
  let R:=fun a=>pd 0 (S i a) z+L z*(S i 1 z*S 1 a z+S i 2 z*S 2 a z)
  have dn:=sn.differentiableAt (by decide)
  have read (k j : Fin 3) : leafII X N k j z = S k 1 z*g 1 j z+S k 2 z*g 2 j z :=
    shape_column_metric dn cx imm.self_of_nhds k j
  have annih (j : Fin 3) (hj : j≠0) : R 1*g 1 j z+R 2*g 2 j z=0 := by
    have eq : leafII X N i j =ᶠ[𝓝 z] fun y=>S i 1 y*g 1 j y+S i 2 y*g 2 j y := by
      filter_upwards [sn.eventually (by decide),eventually_eventually_nhds.mpr cx,imm] with y n c d
      exact shape_column_metric (n.differentiableAt (by decide)) c d i j
    have ds (k : Fin 3) : DifferentiableAt ℝ (S i k) z :=
      differentiableAt_pi.mp ((shape_column_regular sx sn imm.self_of_nhds i).differentiableAt (by decide)) k
    have e:=pd_congr eq 0
    rw [rate i j hi hj,diff_two_products (ds 1) (ds 2) (metric_diff sx 1 j) (metric_diff sx 2 j)] at e
    have dg (k : Fin 3) (hk : k≠0) : pd 0 (g k j) z=2*L z*leafII X N k j z :=
      normal_leaf_metric_rate sx dn dl cx hk hj
    have pair : dot (pd i N z) (pd j N z) = S i 1 z*leafII X N 1 j z+S i 2 z*leafII X N 2 j z := by
      rw [(shape_column_expansion dn cx imm.self_of_nhds i).2]
      change dotProduct (_+_) _=_
      rw [add_dotProduct,smul_dotProduct,smul_dotProduct,
        dotProduct_comm (pd 1 X z) (pd j N z),dotProduct_comm (pd 2 X z) (pd j N z)]
      change S i 1 z*leafII X N j 1 z+S i 2 z*leafII X N j 2 z=_
      rw [(normal_second_form sx dn cx hj (by decide : (1:Fin 3)≠0)).2,
        (normal_second_form sx dn cx hj (by decide : (2:Fin 3)≠0)).2]
    rw [pair,dg 1 (by decide),dg 2 (by decide),read 1 j,read 2 j] at e
    dsimp only [R];linear_combination -e
  obtain ⟨one,two⟩:=leaf_gram_injective imm.self_of_nhds annih
  have van : R a=0 := by fin_cases a <;> first | contradiction | exact one | exact two
  change pd 0 (S i a) z = _
  dsimp only [R] at van;linarith only [van]

end
end Ericksen.Repeated
