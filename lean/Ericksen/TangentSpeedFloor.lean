import Ericksen.TransverseSpeed

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame

/-- Retaining a subsequence preserves the original physical radial band. -/
def AngularBand.subsequence {g p} (b : AngularBand g p) {φ : ℕ → ℕ} (mono : StrictMono φ) :
    AngularBand g (p ∘ φ) :=
  { b with radii := mono.tendsto_atTop.eventually b.radii }

/-- The germ sequence has a compact positive radial band in one of its two
original rotating bodies. This definition uses the physical, unscaled marks. -/
def OneAngularBand {d : Vec 3} (g : ℕ → BasedFrame d) (s t : Generator 0) : Prop :=
  Nonempty (AngularBand s (fun n => inverseCoord (g n).chart (g n).point)) ∨
  Nonempty (AngularBand t (fun n => (g n).point))

/-- The exact two-body first-variation floor, evaluated on the original
generator velocities in the two planes of the very same marked F5 tangent. -/
def TangentSpeedFloor {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c q.u q.v) : Prop :=
  ∃ ε : ℝ,0<ε ∧ ∀ᶠ n in atTop,ε≤max
    ‖gradientCoeffs (s.field (inverseCoord (g (q.index n)).chart (g (q.index n)).point))
      s.rotation (cylinderPlane m.g m.R)‖
    ‖gradientCoeffs (t.field (g (q.index n)).point) t.rotation (cylinderPlane m.h (m.A*m.R))‖

/-- Either original angular band supplies the transverse floor without a
first-variation hypothesis and without choosing a convergent sequence of centers. -/
theorem tangent_speed_floor {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c q.u q.v) (band : OneAngularBand g s t) : TangentSpeedFloor q m := by
  have freq (r : Generator 0) (nz : r.spin≠0) : 0<dot r.spin r.spin :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun eq => nz (dotProduct_self_eq_zero.mp eq.symm))
  rcases band with hs|ht
  · obtain ⟨b⟩:=hs
    let k:=b.subsequence q.increasing
    have f:=k.transverse_floor q.material_limit m.g m.σ m.R m.speed_positive.ne' m.material m.radius
    exact ⟨_,by exact div_pos (mul_pos (mul_pos m.radius (freq _ k.spin_ne)) k.positive) (by norm_num),
      f.mono fun n h => le_max_of_le_left h.le⟩
  · obtain ⟨b⟩:=ht
    let k:=b.subsequence q.increasing
    have e : m.E≠0 := by intro z; have v:=m.volume; rw [z,mul_zero] at v; norm_num at v
    have p:=mul_pos m.positive m.radius
    have f:=k.transverse_floor q.spatial_limit m.h (m.E*m.σ) (m.A*m.R) (mul_ne_zero e m.speed_positive.ne') m.spatial p
    exact ⟨_,by exact div_pos (mul_pos (mul_pos p (freq _ k.spin_ne)) k.positive) (by norm_num),
      f.mono fun n h => le_max_of_le_right h.le⟩

end
end Ericksen.Plane
