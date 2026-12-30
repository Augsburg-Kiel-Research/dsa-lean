/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveMeasurements

/-!
# Fixing tests adaptively in decreasing order of scale

Index zero is the first draw. At any subsequent scale, all test weights,
indicators and dependencies may use the draws already fixed. After the
choices have been made, representative tests from different scales can
be combined into a single reserve comparison.
-/

@[expose] public section

namespace DSA.Reserve.Fixing.Collection

open Finset

variable {p S D : ℕ} {R B G I V E J A X T : Type*}

/-- Extend a prefix by one legal draw. The prefix condition ensures the
test being satisfied is unchanged by the extension. -/
theorem successive [Nonempty R] (C : (Fin p → R) → Fin p → B)
    (prior : ∀ s y z, (∀ t, t < s → y t = z t) → C y s = C z s)
    (test : B → R → Prop) (h : ∀ y s, ∃ r, test (C y s) r) :
    ∃ y, ∀ s, test (C y s) (y s) := by
  have aux (n : ℕ) (hn : n ≤ p) : ∃ y, ∀ s : Fin p, s.val < n → test (C y s) (y s) := by
    induction n with
    | zero => exact ⟨fun _ => Classical.arbitrary R, fun _ hs => False.elim (Nat.not_lt_zero _ hs)⟩
    | succ n ih =>
      let s : Fin p := ⟨n,hn⟩
      obtain ⟨y,hy⟩ := ih (by omega)
      obtain ⟨r,hr⟩ := h y s
      let z := Function.update y s r
      have hold (t : Fin p) (ht : t < s) : y t = z t :=
        (Function.update_of_ne ht.ne r y).symm
      refine ⟨z,fun t ht => ?_⟩
      by_cases he : t = s
      · subst t
        rw [← prior s y z hold]
        exact (show z s = r from Function.update_self s r y).symm ▸ hr
      · have ht' : t < s := lt_of_le_of_ne (show t.val ≤ n by omega) he
        rw [← prior t y z (fun i hi => hold i (hi.trans ht')), ← hold t ht']
        exact hy t ht'
  obtain ⟨y,hy⟩ := aux p le_rfl
  exact ⟨y,fun s => hy s s.isLt⟩

variable [Fintype A] [Fintype V]

/-- Tag each row variable and each event by the scale at which it was
fixed. This aggregation is only used to read off the final scores. -/
def combine (C : Fin p → Collection G V I E J A ℚ) :
    Collection (Fin p × G) V I (Fin p × E) J A ℚ where
  groups e := ((C e.1).groups e.2).map ⟨fun g => (e.1,g),fun _ _ h => (Prod.mk.inj h).2⟩
  terms e j i a :=
    let b := (C e.1).terms e.2 j i a
    ⟨(e.1,b.group),b.weight,b.accept,b.upper⟩
  valid e j i a := (C e.1).valid e.2 j i a
  local_group e j i a := mem_map.mpr ⟨_, (C e.1).local_group e.2 j i a,rfl⟩
  mass_le e j i := (C e.1).mass_le e.2 j i

variable [Nonempty V] [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype E] [Fintype J]

/-- Each draw supplies one family of tests. Later comparisons of
old indices and virtual survivors may use one representative from each
of several draws. The same choices apply to all slots and descendants. -/
theorem adaptive
    (C : (Fin p → G → I → V) → Fin p → Collection G V I E J A ℚ)
    (prior : ∀ s y z, (∀ t, t < s → y t = z t) → C y s = C z s)
    (hS : 8 ≤ S) (hp : p ≤ S) (hd : D+1 ≤ S)
    (hrows : Fintype.card I = S^400)
    (hdeg : ∀ y s e, ((C y s).groups e).card ≤ S^10)
    (hdep : ∀ y s g, (univ.filter fun e => g ∈ (C y s).groups e).card ≤ S^10)
    (htests : Fintype.card J ≤ S^(2000*S)) :
    ∃ y, ∀ b : Sample ℚ X T D,
      (combine (C y)).CoversSample (fun g => y g.1 g.2) S p b →
      WidthTests b (Scales.error S) := by
  let test := fun (c : Collection G V I E J A ℚ) (z : G → I → V) =>
    ∀ b, c.observed z b ≤ c.expected b + 1 / (S : ℚ)^120
  have h (y : Fin p → G → I → V) (s : Fin p) : ∃ z, test (C y s) z := by
    obtain ⟨z,hz⟩ := (C y s).estimates hS hrows (hdeg y s) (hdep y s) htests
    exact ⟨z,fun b => hz b.1 b.2⟩
  obtain ⟨y,hy⟩ := successive C prior test h
  refine ⟨y,fun _ hb => hb.tests hS hp hd ?_⟩
  intro b
  exact hy b.1.1 (b.1.2,b.2)

end DSA.Reserve.Fixing.Collection
