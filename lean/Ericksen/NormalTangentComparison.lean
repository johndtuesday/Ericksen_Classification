import Ericksen.NormalChartCalculus
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
noncomputable section

/-- In an immersed normal chart every tangent vector is a linear combination of its two leaf columns. -/
theorem normal_tangent_span {X N : V → V} {L : V → ℝ} {z : V} (chart : normalChart X N L z)
    (inj : Function.Injective (fderiv ℝ X z)) {v : V} (tan : dot v (N z)=0) :
    ∃ a b : ℝ, v = a • pd 1 X z + b • pd 2 X z := by
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective (f := (fderiv ℝ X z).toLinearMap) inj v
  have eq : v = w 0 • pd 0 X z + (w 1 • pd 1 X z + w 2 • pd 2 X z) := by
    change fderiv ℝ X z w = v at hw
    rw [←hw]; conv_lhs => rw [←basis_sum w,map_sum]
    simp [pd,Fin.sum_univ_three,add_assoc]
  have h:=chart.self_of_nhds
  have per (i : Fin 3) (hi : i≠0) : dotProduct (pd i X z) (N z)=0 :=
    (dotProduct_comm ..).trans (h.2.2.2 i hi)
  rw [eq,h.2.2.1] at tan
  change dotProduct _ _=0 at tan
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,show dotProduct (N z) (N z)=1 from h.2.1,
    per 1 (by decide),per 2 (by decide),mul_zero,mul_one,add_zero] at tan
  have zero: w 0=0 := (mul_eq_zero.mp tan).resolve_right h.1.ne'
  exact ⟨w 1,w 2,by simpa only [zero,zero_smul,zero_add] using eq⟩

/-- The scalar product of a tangent vector with any ambient vector is determined by
their two horizontal readings and the common leaf Gram. -/
theorem matched_tangent_pairing {X H N M : V → V} {L K : V → ℝ} {z : V}
    (cx : normalChart X N L z) (ch : normalChart H M K z)
    (jx : Function.Injective (fderiv ℝ X z)) (jh : Function.Injective (fderiv ℝ H z))
    (gram : ∀ i j : Fin 3, i≠0 → j≠0 → dot (pd i X z) (pd j X z)=dot (pd i H z) (pd j H z))
    {A B C D : V} (ta : dot A (N z)=0) (tc : dot C (M z)=0)
    (ac : ∀ k : Fin 3,k≠0 → dot A (pd k X z)=dot C (pd k H z))
    (bd : ∀ k : Fin 3,k≠0 → dot B (pd k X z)=dot D (pd k H z)) :
    dot A B=dot C D := by
  obtain ⟨a,b,hab⟩:=normal_tangent_span cx jx ta
  let T := a • pd 1 H z + b • pd 2 H z
  have orth (k : Fin 3) (hk : k≠0) : dotProduct (pd k H z) (M z)=0 :=
    (dotProduct_comm ..).trans (ch.self_of_nhds.2.2.2 k hk)
  have tz : dot (C-T) (M z)=0 := by
    change dotProduct _ _=0
    simp only [T,sub_dotProduct,add_dotProduct,smul_dotProduct,orth 1 (by decide),
      orth 2 (by decide),smul_zero,add_zero,sub_zero];exact tc
  have tk (k : Fin 3) (hk : k≠0) : dotProduct (C-T) (pd k H z)=0 := by
    rw [sub_dotProduct];apply sub_eq_zero.mpr
    rw [←show dotProduct A (pd k X z)=dotProduct C (pd k H z) from ac k hk, hab]
    simp only [T,add_dotProduct,smul_dotProduct]
    rw [show dotProduct (pd 1 X z) (pd k X z)=_ from gram 1 k (by decide) hk,
      show dotProduct (pd 2 X z) (pd k X z)=_ from gram 2 k (by decide) hk]
    rfl
  obtain ⟨c,d,hcd⟩:=normal_tangent_span ch jh tz
  have van : dotProduct (C-T) (C-T)=0 := by
    conv_lhs => rhs; rw [hcd]
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,tk 1 (by decide),tk 2 (by decide)]
    simp
  have same := sub_eq_zero.mp (dotProduct_self_eq_zero.mp van)
  rw [hab,same]
  change dotProduct _ _ = dotProduct T D
  simp only [T,add_dotProduct,smul_dotProduct]
  have row (k : Fin 3) (hk : k≠0) : dotProduct (pd k X z) B=dotProduct (pd k H z) D :=
    (dotProduct_comm ..).trans ((bd k hk).trans (dotProduct_comm ..))
  rw [row 1 (by decide),row 2 (by decide)]

/-- Common horizontal Gram as a germ gives common tangential Christoffel readings. -/
theorem matched_leaf_connection {X H : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z) (sh : ContDiffAt ℝ 2 H z)
    (gram : ∀ᶠ y in 𝓝 z,∀ i j : Fin 3,i≠0 → j≠0 → dot (pd i X y) (pd j X y)=dot (pd i H y) (pd j H y))
    {i j k : Fin 3} (hi : i≠0) (hj : j≠0) (hk : k≠0) :
    dot (pd i (pd j X) z) (pd k X z)=dot (pd i (pd j H) z) (pd k H z) := by
  have g (a b : Fin 3) (ha : a≠0) (hb : b≠0) : metricEntry X a b =ᶠ[𝓝 z] metricEntry H a b :=
    gram.mono fun _ h=>h a b ha hb
  have h:=normal_first_kind sx i j k
  rw [pd_congr (g j k hj hk),pd_congr (g i k hi hk),pd_congr (g i j hi hj),←normal_first_kind sh] at h
  linarith

end
end Ericksen.Repeated
