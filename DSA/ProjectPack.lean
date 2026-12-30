/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectError

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Pack the nominal records of each destination. This uses only
its own load bound. Its physical address is fixed, even if its jobs
occupy several disjoint stretches of time. -/

open Box.Availability
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}
variable {γ : Type} [Fintype γ] {Y : Instance γ} {M : Menu P Q}

variable {Z : Instance ι} {α : Type} {d : α} {I : Seg} {a L : ℚ}

def piece (Z : Instance ι) (u : ι → ℚ) (i : ι) : Seg := (u i,u i+Z.height i)

def InPlace (Z : Instance ι) (f : ι → α) (d : α) (I : Seg) (u : ι → ℚ) :=
  (∀ i, f i = d → Contains I (piece Z u i)) ∧
    ∀ i j, f i = d → f j = d → i ≠ j → Z.Meet i j → Apart (piece Z u i) (piece Z u j)

omit [DecidableEq ι] in
theorem pack_small [DecidableEq α] (f : ι → α) (ha : 0 < a) (ha' : a ≤ 1)
    (hu : (1+a)*L ≤ width I)
    (hl : ∀ t, load Z (fun i => if f i = d then Z.height i else 0) t ≤ L)
    (hh : ∀ i, f i = d → Z.height i ≤ Box.rho a*L) :
    ∃ u, InPlace Z f d I u := by
  let S := univ.filter (fun i => f i = d)
  let W := Box.Ordinary.restrictTo Z S
  have hp : W.peak ≤ L := by
    apply Instance.peak_le
    intro t
    rw [Box.load_eq]
    change load W (fun i => Z.height i.val) t ≤ L
    rw [Box.Ordinary.restrict_load Z S Z.height,Box.here,sum_filter]
    unfold S
    rw [sum_filter]
    apply le_trans _ (hl t)
    refine sum_le_sum fun i _ => ?_
    dsimp only
    split_ifs <;> exact le_rfl
  obtain ⟨z,hz⟩ := Box.small_requests W ha ha' hp (fun i => hh _ (mem_filter.mp i.property).2)
  let u (i : ι) := if h : i ∈ S then I.1 + z ⟨i,h⟩ else 0
  have h (i : ι) (hi : f i = d) : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  refine ⟨u,?_,?_⟩
  · intro i hi
    let j : ↥S := ⟨i,h i hi⟩
    have h1 : 0 ≤ z j := by exact_mod_cast hz.bottom j
    have h2 : z j + Z.height i ≤ (1+a)*L := by
      exact_mod_cast (show (z j:ℝ) + Z.height i ≤ ((1+a)*L:ℚ) from hz.top j)
    have h3 : z j + Z.height i ≤ I.2-I.1 := h2.trans hu
    change I.1 ≤ u i ∧ u i + Z.height i ≤ I.2
    have he : u i = I.1 + z j := dite_eq_left (h i hi)
    rw [he]
    constructor <;> linarith
  intro i j hi hj hn hm
  let x : ↥S := ⟨i,h i hi⟩
  let y : ↥S := ⟨j,h j hj⟩
  have hi' : u i = I.1 + z x := dite_eq_left (h i hi)
  have hj' : u j = I.1 + z y := dite_eq_left (h j hj)
  change u i + Z.height i ≤ u j ∨ u j + Z.height j ≤ u i
  rw [hi',hj']
  rcases hz.sep x y (fun e => hn (congrArg Subtype.val e)) hm with h1|h1
  · have hh : z x + W.height x ≤ z y := by exact_mod_cast h1
    change z x + Z.height i ≤ z y at hh
    left; linarith
  have hh : z y + W.height y ≤ z x := by exact_mod_cast h1
  change z y + Z.height j ≤ z x at hh
  right; linarith

namespace Route
variable (r : Route M Y)

theorem dormant {e : Entry ι} (he : e ∉ rooms (M.entries (P.part t)))
    (hs : e.shared) : r.demand (some e) t = 0 := by
  refine sum_eq_zero fun j _ => ?_
  split
  next h =>
    dsimp only
    split
    next hj => exact (he (mem_filter.mpr ⟨(r.used h hj).1,hs⟩)).elim
    exact rfl
  exact rfl

theorem private_job (hs : ¬e.shared)
    {j : Objects X p γ} (hj : r.place j = some e) :
    ∃ i : ↥(rest X p), j = .inl i ∧ 0 < e.gain i := by
  rcases j with i|b
  · exact ⟨i,rfl,(r.chosen (mem_rest.mp i.property) hj).1.symm ▸ X.pos i⟩
  exact (hs (mem_filter.mp (r.packed hj _ (Y.active_start b)).1).2).elim

theorem in_private (he : e ∈ M.entries k) (hs : ¬e.shared) :
    ∃ u, InPlace (objects X p Y) r.place (some e) e.seg u := by
  obtain ⟨i,_,hw,hg⟩ := ((M.plan _).good e he).single hs
  refine ⟨fun _ => e.seg.1,?_,?_⟩
  · intro j hj
    obtain ⟨x,rfl,hx⟩ := r.private_job hs hj
    have h : X.height i ≤ e.seg.2-e.seg.1 := hw
    refine ⟨le_rfl,?_⟩
    change e.seg.1 + X.height x ≤ e.seg.2
    rw [hg _ hx]
    linarith
  intro j l hj hl hn _
  obtain ⟨x,rfl,hx⟩ := r.private_job hs hj
  obtain ⟨y,rfl,hy⟩ := r.private_job hs hl
  exact (hn (congrArg Sum.inl (Subtype.ext ((hg _ hx).trans (hg _ hy).symm)))).elim

theorem in_room (he : e ∈ M.entries k) (hs : e.shared) :
    ∃ u, InPlace (objects X p Y) r.place (some e) e.seg u := by
  obtain ⟨w,V,hw,hv,hu,hh,_,hl⟩ := ((M.plan _).good e he).room hs
  have h0 := p.tip_pos.trans_le hw
  refine pack_small _ p.bp p.b1 hu ?_ ?_
  · intro t
    by_cases h : e ∈ rooms (M.entries (P.part t))
    · exact (r.room_demand h).trans (add_le_add (hl _)
        (p.error_small.trans (mul_le_mul_of_nonneg_left hw p.bp.le)))
    change r.demand (some e) t ≤ _
    rw [r.dormant h hs]
    exact add_nonneg hv (mul_pos p.bp h0).le
  intro j hj
  refine le_trans ?_ (p.fit_small h0.le (le_add_of_nonneg_left hv))
  rcases j with i|b
  · have hi := mem_rest.mp i.property
    exact hh i hi ((r.chosen hi hj).1.symm ▸ X.pos i)
  exact (r.height b).trans_le (p.box_small.trans (mul_le_mul_of_nonneg_left hw p.ηp.le))

def band (Q : Frame X p y H) : Place ι → Seg
  | none => (Q.zone.2,p.nominal*Q.U)
  | some e => e.seg

theorem in_band (d : Place ι) :
    ∃ u, InPlace (objects X p Y) r.place d (band Q d) u := by
  rcases d with _|e
  · refine pack_small _ p.bp p.b1 (L := Q.spill) ?_
      (fun t => (r.spill_demand t).trans Q.spill_bound) ?_
    · change (1+p.b)*Q.spill ≤ p.nominal*Q.U-Q.zone.2
      linarith [Q.zone_end]
    intro i hi
    apply (r.spill_height hi).trans
    simpa using p.fit_small (w := 1) zero_le_one (L := Q.spill) (by simpa using Q.spill_ge)
  by_cases hn : ∃ j, r.place j = some e
  · obtain ⟨j,hj⟩ := hn
    have he := (r.used ((objects X p Y).active_start j) hj).1
    by_cases hs : e.shared
    · exact r.in_room he hs
    exact r.in_private he hs
  push Not at hn
  exact ⟨fun _ => 0,fun j hj => (hn j hj).elim,fun j _ hj => (hn j hj).elim⟩

end Route

namespace Route
variable (r : Route M Y)

theorem inside_band (j : Objects X p γ) :
    Contains (0,p.nominal*Q.U) (band Q (r.place j)) := by
  have hh : 0 ≤ Q.zone.2 :=
    mul_nonneg (zero_le_one.trans (p.stretch_one _)) (zero_le_one.trans Q.one)
  have hc : Q.zone.2 ≤ p.nominal*Q.U := by
    rw [← Q.zone_end]
    exact le_add_of_nonneg_right (mul_nonneg (add_pos zero_lt_one p.bp).le
      (p.bp.le.trans Q.spill_ge))
  cases hd : r.place j with
  | none => exact ⟨hh,le_rfl⟩
  | some e =>
    have he := r.used ((objects X p Y).active_start j) hd
    exact Contains.trans (I := Q.zone) ⟨le_rfl,hc⟩ ((M.plan _).site e he.1)

theorem apart_band {i j : Objects X p γ}
    (hm : (objects X p Y).Meet i j) (hn : r.place i ≠ r.place j) :
    Apart (band Q (r.place i)) (band Q (r.place j)) := by
  obtain ⟨t,hi,hj⟩ := (objects X p Y).meet_iff.mp hm
  cases h1 : r.place i <;> cases h2 : r.place j
  · exact (hn (h1.trans h2.symm)).elim
  · exact .inr ((M.plan _).site _ (r.used hj h2).1).2
  · exact .inl ((M.plan _).site _ (r.used hi h1).1).2
  obtain ⟨he,hb⟩ := r.used hi h1
  obtain ⟨hf,hc⟩ := r.used hj h2
  exact (M.plan _).sep _ he _ hf
    (fun h => hn (h1.trans ((congrArg some h).trans h2.symm))) t hb hc

theorem nominal (r : Route M Y) : (objects X p Y).Feasible ((p.nominal*Q.U:ℚ):ℝ) := by
  choose v hv using r.in_band
  let Z := objects X p Y
  let u (j : Objects X p γ) := v (r.place j) j
  have hx (j) : Contains (band Q (r.place j)) (piece Z u j) :=
    (hv _).1 j rfl
  have hu (j) := (r.inside_band j).trans (hx j)
  refine ⟨fun j => (u j:ℝ),?_,?_,?_,?_⟩
  · exact_mod_cast mul_nonneg (zero_le_one.trans p.nominal_ge) (zero_le_one.trans Q.one)
  · intro j
    exact_mod_cast (show 0 ≤ u j from (hu j).1)
  · intro j
    exact_mod_cast (show u j + (objects X p Y).height j ≤ p.nominal*Q.U from (hu j).2)
  intro i j hn hm
  have hs : Apart (piece Z u i) (piece Z u j) := by
    by_cases he : r.place i = r.place j
    · simp only [piece,u,he]
      exact (hv _).2 i j he rfl hn hm
    exact ((((r.apart_band hm he).sub (hx i)).symm).sub (hx j)).symm
  exact_mod_cast (show u i + (objects X p Y).height i ≤ u j ∨
    u j + (objects X p Y).height j ≤ u i from hs)

end Route

end
end DSA.Project
