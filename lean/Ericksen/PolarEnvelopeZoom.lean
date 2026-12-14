import Ericksen.PolarDyadicRecords

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

variable {Z : Type*}

/-- Supremum over genuine marked labels at positive physical radius at most s.
Adjoining zero also defines the envelope when the admissible set is empty. -/
def poleEnvelope (r b : Z→ℝ) (s : ℝ) : ℝ :=
  sSup (insert 0 (b '' {z | 0<r z ∧ r z≤s}))

/-- Every actual reading in a radius section is bounded by the envelope. -/
theorem pole_envelope_laws (r b : Z→ℝ) {C : ℝ} (bound : ∀ z,0<r z → r z≤1 → b z≤C) :
    MonotoneOn (poleEnvelope r b) (Ioc 0 1) ∧ ∀ s : ℝ,s≤1 →
      0≤poleEnvelope r b s ∧ (∀ z,0<r z → r z≤s → b z≤poleEnvelope r b s) ∧
      (0<poleEnvelope r b s → ∃ z,0<r z ∧ r z≤s ∧ poleEnvelope r b s/2 < b z) := by
  have bd (s : ℝ) (h : s≤1) : BddAbove (insert 0 (b '' {z | 0<r z ∧ r z≤s})):=by
    refine ⟨max 0 C,?_⟩;rintro v (rfl|⟨z,hz,rfl⟩)
    · exact le_max_left .. 
    · exact (bound z hz.1 (hz.2.trans h)).trans (le_max_right ..)
  have mem (s : ℝ) : 0∈insert 0 (b '' {z | 0<r z ∧ r z≤s}):=mem_insert .. 
  refine ⟨?_,?_⟩
  · intro s hs t ht st;apply csSup_le_csSup (bd t ht.2) ⟨0,mem s⟩
    exact insert_subset_insert (image_mono fun z hz=>⟨hz.1,hz.2.trans st⟩)
  · intro s hs;refine ⟨le_csSup (bd s hs) (mem s),fun z p h=>le_csSup (bd s hs) (mem_insert_of_mem _ ⟨z,⟨p,h⟩,rfl⟩),?_⟩
    intro pos
    by_contra! no
    have half : poleEnvelope r b s≤poleEnvelope r b s/2:=by
      apply csSup_le ⟨0,mem s⟩
      rintro v (rfl|⟨z,h,rfl⟩)
      · exact (half_pos pos).le
      · exact no z h.1 h.2
    linarith

/-- An unbounded envelope ratio selects actual labels of positive amplitude on
dyadic scales. At the marks the normalized amplitude is one, it is bounded by
four throughout the doubled section, and physical marking radius divided by
amplitude tends to zero. The angular labels need not be compact. -/
theorem pole_envelope_zoom (r b : Z→ℝ) (nonneg : ∀ z,0≤b z) {C : ℝ}
    (bound : ∀ z,0<r z → r z≤1 → b z≤C)
    (unb : ∀ A : ℝ,∃ s∈Ioc (0:ℝ) 1,A*s<poleEnvelope r b s) :
    ∃ (j : ℕ→ℕ) (z : ℕ→Z),StrictMono j ∧
      Tendsto (fun n=>poleDyadic (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n=>r (z n)/b (z n)) atTop (𝓝 0) ∧
      ∀ n,0<r (z n) ∧ r (z n)≤poleDyadic (j n) ∧ 0<b (z n) ∧
        b (z n)/b (z n)=1 ∧ ∀ w,0<r w → r w≤2*poleDyadic (j n) → b w/b (z n)∈Icc 0 4 := by
  let M:=poleEnvelope r b
  obtain ⟨mono,laws⟩:=pole_envelope_laws r b bound
  obtain ⟨j,mj,small,high,good⟩:=pole_dyadic_record_scales M mono unb
  obtain ⟨N,hN⟩:=eventually_atTop.mp (high.eventually_gt_atTop 0)
  let φ:=fun n=>n+N;have mf : StrictMono φ:=fun _ _ h=>Nat.add_lt_add_right h N
  let s:=fun n=>poleDyadic (j (φ n))
  have g (n) :=good (φ n)
  have pos (n) : 0<M (s n):=(div_pos_iff_of_pos_right (g n).1).mp (hN (φ n) (Nat.le_add_left ..))
  have cut (n) : s n≤1:=by have h:=g n;change 0<s n ∧ 2*s n≤1 ∧ _ at h;linarith [h.1,h.2.1]
  choose z p hit amp using fun n=>(laws (s n) (cut n)).2.2 (pos n)
  have bright (n) : 0<b (z n):=(half_pos (pos n)).trans (amp n)
  have H : Tendsto (fun n=>M (s n)/s n) atTop atTop:=high.comp mf.tendsto_atTop
  have decay : Tendsto (fun n=>2*(M (s n)/s n)⁻¹) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero.comp H).const_mul 2
  have ratio (n) : r (z n)/b (z n)≤2*(M (s n)/s n)⁻¹:=by
    rw [inv_div]
    apply (div_le_iff₀ (bright n)).mpr
    have h:=amp n
    calc
      r (z n) ≤ s n:=hit n
      _ ≤ 2*(s n/M (s n))*b (z n):=by
        change M (s n)/2<b (z n) at h
        rw [show 2*(s n/M (s n))*b (z n)= (2*s n*b (z n))/M (s n) by ring]
        apply (le_div_iff₀ (pos n)).mpr
        nlinarith only [mul_pos (g n).1 (sub_pos.mpr h)]
  refine ⟨j ∘ φ,z,mj.comp mf,small.comp mf.tendsto_atTop,
    squeeze_zero (fun n=>div_nonneg (p n).le (bright n).le) ratio decay,?_⟩
  intro n;refine ⟨p n,hit n,bright n,div_self (bright n).ne',?_⟩
  intro w pw hw
  refine ⟨div_nonneg (nonneg _) (bright n).le,(div_le_iff₀ (bright n)).mpr ?_⟩
  have cap:=((laws (2*s n) (g n).2.1).2.1 w pw hw).trans (g n).2.2
  have above:=amp n;change M (s n)/2<b (z n) at above
  linarith

end
end Ericksen.Plane.Dilation
