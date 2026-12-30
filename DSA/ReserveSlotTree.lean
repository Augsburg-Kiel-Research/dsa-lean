/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTreePeriods

/-!
# States and frames from the time tree

Compute the actual changes of the expanded earlier envelopes in the
copy, sum them in the neighborhood of each slot, and continue exactly
in periods meeting a large variation. The choices of uniforms, one per
row and period in the copy, are the only random inputs.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ)

def gridHit (j : Fin (D+2)) (x : T.Atom y) (i : ι) :=
  decide (∃ z ∈ T.strip y i, (T.mesh y).index j.val x = (T.mesh y).index j.val z)

noncomputable def occupiedCopy {V : Node ι} {d : ℕ} (hv : V ∈ T.copies d)
    (hn : V.times.Nonempty) : Copy ι (T.Atom y) (D+2) V.last :=
  scaleCopy (X := T.envelopes) (α := markSize D) (a := error D) (R := T.root) (e := d) T.root_starts (error_pos T.large) hv hn (stages D) (T.gridHit y)

theorem occupiedCopy_iff {V : Node ι} {d : ℕ} (hv : V ∈ T.copies d)
    (hn : V.times.Nonempty) (j : Fin (D+2)) (x : T.Atom y) (k : ℕ) :
    (T.occupiedCopy y hv hn).occupied j x k ↔
      (T.region y d {Node.time hn k}).occupied j.val x := by
  classical
  apply Iff.trans (scaleCopy_occupied (X := T.envelopes) (α := markSize D) (a := error D)
    (R := T.root) (e := d) T.root_starts (error_pos T.large) hv hn (stages D) (T.gridHit y) j x k)
  constructor
  · rintro ⟨q,hq,hd,hx,ht⟩
    obtain ⟨z,hz,he⟩ := of_decide_eq_true hx
    exact ⟨z,⟨_,mem_singleton_self _,q,mem_filter.mpr ⟨hq,ht⟩,hd,hz⟩,he⟩
  · rintro ⟨z,⟨t,ht,q,hq,hd,hz⟩,he⟩
    obtain rfl := mem_singleton.mp ht
    obtain ⟨hf,ha⟩ := mem_filter.mp hq
    exact ⟨q,hf,hd,decide_eq_true ⟨z,hz,he⟩,ha⟩

theorem occupiedCopy_total {V : Node ι} {d : ℕ} (hv : V ∈ T.copies d)
    (hn : V.times.Nonempty) :
    (∑ k ∈ range V.last, (T.occupiedCopy y hv hn).variation (T.mesh y).mass k) ≤
      ((D+2 : ℕ) : ℚ)*2 :=
  (T.occupiedCopy y hv hn).total (fun x => ((T.mesh y).mass_pos x).le)
    (T.mesh y).total.le

noncomputable def nearChange {V : Node ι} {d : ℕ} (hv : V ∈ T.copies d)
    (hn : V.times.Nonempty) (x : ℤ) : ℚ :=
  let axis := coord (marks T.envelopes (markSize D) V) ∘ Node.time hn
  let b := ((4*(base D)^8 : ℕ) : ℤ)
  ∑ k ∈ range V.last, if x-b ≤ axis k ∧ axis (k+1) ≤ x+b
    then (T.occupiedCopy y hv hn).variation (T.mesh y).mass k else 0

def busy (d : ℕ) (V : Node ι) (P : Finset ℚ) : Prop :=
  ∃ (hv : V ∈ T.copies d) (hn : V.times.Nonempty) (x : ℚ), x ∈ P ∧
    1 / (base D : ℚ)^120 < T.nearChange y hv hn (T.position d x)

/-- A variate is required only on a period of a nonempty copy. -/
abbrev Coins (ι : Type) (D : ℕ) :=
  ℕ → Node ι → RowId D → Finset ℚ → Fin (Draw.samples D)

noncomputable def decision (z : Coins ι D) (d : ℕ) (V : Node ι)
    (r : RowId D) (P : Finset ℚ) : Option (Finset ℚ × Fin (Draw.samples D)) := by
  classical
  exact if d = 0 ∨ ¬ T.busy y d V P then some (P,z d V r P) else none

noncomputable def schedule (z : Coins ι D) (d : ℕ) (t : ℚ) : Stops D := by
  classical
  exact fun r => if T.hasCopy d t then
    T.decision y z d (T.copyAt d t) r (T.period d t r) else none

noncomputable def frame (z : Coins ι D) (d : ℕ) (t : ℚ) : Frame D where
  depth := d
  stops := T.schedule y z d t
  times := (T.copyAt (d+1) t).times
  nonempty := ⟨t,T.in_copy _ t⟩
  covers s hs := by
    intro r P u he
    unfold schedule decision at he
    split_ifs at he
    obtain ⟨hp,_⟩ := Prod.mk.inj (Option.some.inj he)
    exact hp ▸ inside_period hs r

noncomputable def route (z : Coins ι D) (t : ℚ) :=
  (List.range (stages D)).map fun d => T.frame y z d t

theorem route_length (z : Coins ι D) (t : ℚ) :
    (T.route y z t).length = stages D := by simp [route]

theorem route_slot (z : Coins ι D) (t : ℚ) :
    ∀ f ∈ T.route y z t, t ∈ f.times := by
  intro f hf
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hf
  exact T.in_copy _ t

variable {T y} {s t : ℚ} {q : Ranked ι} {d : ℕ}

theorem frame_same (z : Coins ι D) (hs : s ∈ (T.copyAt (d+1) t).times)
    (he : T.copyAt (d+1) s = T.copyAt (d+1) t) :
    T.frame y z d s = T.frame y z d t := by
  classical
  obtain ⟨hh,hp,hx⟩ := same_parent_copy hs
  have hσ : T.schedule y z d s = T.schedule y z d t := by
    funext r
    have ep := period_eq (r := r) hp (by rw [hx]; exact fun _ => Iff.rfl)
    simp only [schedule,hh,hp,ep]
  unfold frame
  congr

theorem frame_earlier (z : Coins ι D) (hs : q ∈ T.rankedAt T.root s)
    (ht : q ∈ T.rankedAt T.root t) (hd : d < q.depth) :
    T.frame y z d s = T.frame y z d t := by
  have he := (active_copy hs ht hd).2.2
  exact frame_same z (he ▸ T.in_copy _ s) he

theorem frame_home {h : T.Witness y} (z : Coins ι D) (hs : q ∈ T.rankedAt T.root s)
    (ht : q ∈ T.rankedAt T.root t) (hn : ¬crosses h q) (hd : d ≤ q.depth) :
    (T.frame y z d s).stops (serial D (h.home q.label)) =
      (T.frame y z d t).stops (serial D (h.home q.label)) := by
  classical
  obtain ⟨h₁,h₂,he⟩ := active_copy hs ht hd
  simp only [frame,schedule,h₁,h₂,ite_true,he,home_period hn hs ht hd]

end DSA.Parameters.Trial
