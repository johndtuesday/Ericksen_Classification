import Ericksen.SectionMargins

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def SectionDevelopment.tail {c s M L} (w : SectionDevelopment c s M L) (N : ℕ) :
    SectionDevelopment c (fun n => s (n+N)) M L where
  plane := w.plane
  velocity := w.velocity
  rotation := w.rotation
  factor := w.factor
  positive := w.positive
  inner := w.inner
  normal := w.normal
  based n := w.based (n+N)
  base_limit := w.base_limit.comp (tendsto_add_atTop_nat N)
  spin_limit := w.spin_limit.comp (tendsto_add_atTop_nat N)
  displacement_limit x hx := (w.displacement_limit x hx).comp (tendsto_add_atTop_nat N)
  positions := w.positions.reindex (fun n => n+N)

def MatchedDevelopment.tail {c s t} (w : MatchedDevelopment c s t) (N : ℕ) :
    MatchedDevelopment c (fun n => s (n+N)) (fun n => t (n+N)) where
  source := w.source.tail N
  target := w.target.tail N
  scales n := w.scales (n+N)
  small := w.small.comp (tendsto_add_atTop_nat N)
  positive n := w.positive (n+N)
  patches n := w.patches (n+N)
  orient := (tendsto_add_atTop_nat N).eventually w.orient
  source_coeff := w.source_coeff
  target_coeff := w.target_coeff
  axial_ne := w.axial_ne
  variation := by obtain ⟨e,pos,ev⟩ := w.variation; exact ⟨e,pos,(tendsto_add_atTop_nat N).eventually ev⟩
  source_metric := w.source_metric
  target_metric := w.target_metric
  target_sq := w.target_sq
  symbol₀ := w.symbol₀
  symbol₁ := w.symbol₁

theorem MatchedDevelopment.common_margins {c s t} (w : MatchedDevelopment c s t)
    (src : 0<dot w.source.velocity w.source.velocity)
    (tgt : 0<dot w.target.velocity w.target.velocity) (ang : c.angular≠0) :
    ∃ N : ℕ, SectionMargins c.patch (fun n => s (n+N)) ∧ SectionMargins c.patch (fun n => t (n+N)) := by
  have small : Tendsto (fun n => (t n).scale) atTop (𝓝 0) := w.small.congr (fun n => (w.scales n).symm)
  obtain ⟨u,d,pu,pd,src⟩ := w.source.margin_tail w.small src one_ne_zero
  obtain ⟨v,e,pv,pe,tgt⟩ := w.target.margin_tail small tgt ang
  obtain ⟨N,h⟩ := eventually_atTop.mp (src.and tgt)
  have b (n : ℕ) := h (n+N) (Nat.le_add_left ..)
  exact ⟨N,⟨⟨u,pu,fun n x hx => ((b n).1 x hx).1⟩,⟨d,pd,fun n x hx => ((b n).1 x hx).2⟩⟩,
    ⟨⟨v,pv,fun n x hx => ((b n).2 x hx).1⟩,⟨e,pe,fun n x hx => ((b n).2 x hx).2⟩⟩⟩

/-- The actual connected analytic developments suffice for Lemma H.1
with fixed base force readings. One common tail and one full box work
for both bodies. No uniform pressure-germ radius is required. -/
theorem phase_on_common_box (c : Cylinder) (s t : ℕ → OrbitSection) (shape : c.ShapeRegular)
    (w : MatchedDevelopment c s t) (src : 0<dot w.source.velocity w.source.velocity)
    (plus minus : ℝ)
    (sp : ∀ n, forceSlope (placed (w.patches n).chart) (s n).generator (w.patches n).chart.base.coords=plus)
    (tp : ∀ n, forceSlope (inverseCoord (w.patches n).chart) (t n).generator
      (placed (w.patches n).chart (w.patches n).chart.base.coords)=minus) :
    let q := fun n => sectionZoom (s n) (t n)
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  obtain ⟨N,hs,ht⟩ := w.common_margins src (w.target_sq ▸ shape.target_positive) shape.angular_ne
  obtain ⟨amp,lo,hi,ψ,mono,e,unit,null,cv⟩ := phase_of_developed_patches _ _ _ shape (w.tail N) hs ht
    plus minus (fun n => sp (n+N)) (fun n => tp (n+N))
  exact ⟨(tendsto_add_atTop_iff_nat N).mp amp,lo,hi,(fun j => j+N) ∘ ψ,
    (show StrictMono (fun j : ℕ => j+N) from fun _ _ lt => Nat.add_lt_add_right lt N).comp mono,e,unit,null,cv⟩

end
end Ericksen.Phase
