import Ericksen.NormalRulerComparison
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Subtraction of the two measured normal evolutions eliminates the squared shape.
The intrinsic Hessian of the lapse vanishes and the covariant second form evolves by its squared shape. -/
theorem paired_lapse_evolution {X H N M : V → V} {L : V → ℝ} {z : V} {t : ℝ} (pos : 0<t) (distinct : t≠1)
    (sx : ContDiffAt ℝ 2 X z) (sh : ContDiffAt ℝ 2 H z) (sn : ContDiffAt ℝ 2 N z)
    (sm : ContDiffAt ℝ 2 M z) (sl : ContDiffAt ℝ 2 L z)
    (cx : normalChart X N L z) (ch : normalChart H M (fun y=>t*L y) z) (gr : sharedLeafGram X H z)
    (jx : Function.Injective (fderiv ℝ X z)) (jh : Function.Injective (fderiv ℝ H z))
    {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    pd i (pd j L) z = -dot (pd 0 N z) (pd i (pd j X) z) ∧
    pd 0 (leafII X N i j) z = L z*dot (pd i N z) (pd j N z) := by
  obtain ⟨grad,square⟩ := compared_normal_contractions sx sh sn sm sl cx ch gr jx jh hi hj
  have regular : DifferentiableAt ℝ (leafII H M i j) z := by
    change DifferentiableAt ℝ (fun y => ∑ k : Fin 3, pd i M y k * pd j H y k) z
    apply DifferentiableAt.sum (u:=Finset.univ)
    intro k _
    exact (differentiableAt_pi.mp ((normal_pd_regular (k:=1) sm i).differentiableAt (by decide)) k).mul
      (differentiableAt_pi.mp ((normal_pd_regular (k:=1) sh j).differentiableAt (by decide)) k)
  have eq:=pd_congr (compared_second_forms sx sh sn sm sl cx ch gr hi hj) 0
  rw [normal_pd_scale t regular,normal_second_variation sx sn sl cx i hj,
    normal_second_variation sh sm (contDiffAt_const.mul sl) ch i hj] at eq
  have leq : pd j (fun y=>t*L y) =ᶠ[𝓝 z] fun y=>t*pd j L y :=
    (sl.eventually (by decide)).mono fun _ s=>normal_pd_scale t (s.differentiableAt (by decide)) j
  rw [pd_congr leq,normal_pd_scale t ((normal_pd_regular (k:=1) sl j).differentiableAt (by decide)),
    ←grad,square] at eq
  have nz : t^2-1≠0 := by
    rw [show t^2-1=(t-1)*(t+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr distinct) (by linarith)
  have van : (t^2-1)*(pd i (pd j L) z+dot (pd 0 N z) (pd i (pd j X) z))=0 := by
    linear_combination eq
  have h:=(mul_eq_zero.mp van).resolve_left nz
  exact ⟨by linarith,by rw [normal_second_variation sx sn sl cx i hj];linarith⟩

/-- The paired normal-coordinate metric data; each development is an immersion,
with a shared leaf Gram and transverse speeds L and tL. -/
def pairedNormalGram (X H : V → V) (L : V → ℝ) (t : ℝ) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z, 0 < L y ∧ Function.Injective (fderiv ℝ X y) ∧ Function.Injective (fderiv ℝ H y) ∧
    dot (pd 0 X y) (pd 0 X y) = (L y)^2 ∧ dot (pd 0 H y) (pd 0 H y) = (t*L y)^2 ∧
    (∀ i : Fin 3, i ≠ 0 → dot (pd 0 X y) (pd i X y)=0 ∧ dot (pd 0 H y) (pd i H y)=0) ∧
    ∀ i j : Fin 3, i≠0 → j≠0 → dot (pd i X y) (pd j X y)=dot (pd i H y) (pd j H y)

/-- The two oriented coordinate normals and both normal-chart germs come directly from the Gram data. -/
theorem paired_coordinate_normals {X H : V → V} {L : V → ℝ} {z : V} {t : ℝ} (pos : 0<t)
    (sx : ContDiffAt ℝ 3 X z) (sh : ContDiffAt ℝ 3 H z) (sl : ContDiffAt ℝ 2 L z)
    (g : pairedNormalGram X H L t z) :
    ∃ N M : V → V, ContDiffAt ℝ 2 N z ∧ ContDiffAt ℝ 2 M z ∧
      normalChart X N L z ∧ normalChart H M (fun y=>t*L y) z ∧ sharedLeafGram X H z := by
  obtain ⟨N,sn,cx⟩:=normal_chart_of_gram sx sl (g.mono fun y h=>⟨h.1,h.2.2.2.1,fun i hi=>(h.2.2.2.2.2.1 i hi).1⟩)
  obtain ⟨M,sm,ch⟩:=normal_chart_of_gram sh (contDiffAt_const.mul sl : ContDiffAt ℝ 2 (fun y=>t*L y) z)
    (g.mono fun y h=>⟨mul_pos pos h.1,h.2.2.2.2.1,fun i hi=>(h.2.2.2.2.2.1 i hi).2⟩)
  exact ⟨N,M,sn,sm,cx,ch,g.mono fun _ h=>h.2.2.2.2.2.2⟩

/-- The exact preceding checkpoint: the tangent gradient W of L pairs with each
coordinate acceleration as its second lapse derivative, including off-diagonal entries. -/
theorem normal_lapse_hessian {X H : V → V} {L : V → ℝ} {z : V} {t : ℝ} (pos : 0<t) (distinct : t≠1)
    (sx : ContDiffAt ℝ 3 X z) (sh : ContDiffAt ℝ 3 H z) (sl : ContDiffAt ℝ 2 L z)
    (g : pairedNormalGram X H L t z) :
    ∃ W : V, dot W (pd 0 X z)=0 ∧ (∀ i : Fin 3,i≠0 → dot W (pd i X z)=pd i L z) ∧
      ∀ i j : Fin 3,i≠0 → j≠0 → pd i (pd j L) z=dot W (pd i (pd j X) z) := by
  obtain ⟨N,M,sn,sm,cx,ch,gr⟩:=paired_coordinate_normals pos sx sh sl g
  have x2:=sx.of_le (by decide : (2:WithTop ℕ∞)≤3)
  have dn:=sn.differentiableAt (by decide)
  have neg (v : V) : dot (-pd 0 N z) v = -dot (pd 0 N z) v := neg_dotProduct ..
  refine ⟨-pd 0 N z,?_,?_,?_⟩
  · rw [neg,cx.self_of_nhds.2.2.1,show dot (pd 0 N z) (L z • N z)=L z * dot (pd 0 N z) (N z) from dotProduct_smul ..,
      normal_derivative_tangent dn cx,mul_zero,neg_zero]
  · intro i hi; rw [neg,normal_rate_reading x2 dn (sl.differentiableAt (by decide)) cx i hi,neg_neg]
  · intro i j hi hj
    rw [neg];exact (paired_lapse_evolution pos distinct x2 (sh.of_le (by decide)) sn sm sl cx ch gr
      g.self_of_nhds.2.1 g.self_of_nhds.2.2.1 hi hj).1

end
end Ericksen.Repeated
