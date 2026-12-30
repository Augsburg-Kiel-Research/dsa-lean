/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupLogGroups

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
open DSA.Machine.Boxing (Item Entry item)
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer} {gs : List (List ι)} {f : ι → ℕ}
variable {ys zs : List ℕ} {b : ℕ} {F : ℕ → ℕ} {e : E}

structure Counts (Y Z : Answer) (m : Mem) : Prop where
  old1 : m 54 = Y.1.length
  old2 : m 55 = Y.2.length
  old3 : m 56 = Y.2.flatten.length
  new1 : m 5 = Z.1.length
  new2 : m 14 = Z.2.length
  new3 : m 15 = Z.2.flatten.length

structure SpaceFor (Y Z : Answer) (N : ℕ) : Prop where
  labels : Y.1.length+Z.1.length ≤ N
  groups : Y.2.length+Z.2.length ≤ N
  members : Y.2.flatten.length+Z.2.flatten.length ≤ N

theorem SpaceFor.weaken (h : SpaceFor Y Z N) (hn : N ≤ B) : SpaceFor Y Z B :=
  ⟨h.labels.trans hn,h.groups.trans hn,h.members.trans hn⟩

theorem Counts.keep (h : Counts Y Z m) (hr : Area (logArea d k) m n) : Counts Y Z n :=
  ⟨(logArea.cursor hr (by decide) (by decide)).trans h.old1,
    (logArea.cursor hr (by decide) (by decide)).trans h.old2,
    (logArea.cursor hr (by decide) (by decide)).trans h.old3,
    (logArea.cursor hr (by decide) (by decide)).trans h.new1,
    (logArea.cursor hr (by decide) (by decide)).trans h.new2,
    (logArea.cursor hr (by decide) (by decide)).trans h.new3⟩

def updateCounts :=
  set (.lit 54) (reg 54+reg 5) ▷ set (.lit 55) (reg 55+reg 14) ▷ set (.lit 56) (reg 56+reg 15)

theorem updateCounts_spec (I : Words) (h : Counts Y Z m) (hs : SpaceFor Y Z B) :
    ∃ n, Runs B I updateCounts m n 3 ∧ Writes 54 56 m n ∧
      n 54 = (combine Y Z).1.length ∧ n 55 = (combine Y Z).2.length ∧
      n 56 = (combine Y Z).2.flatten.length := by
  have ha := ((register (B := B) (I := I) h.old1).add (register h.new1)).assign 54 hs.labels
  have hw := (Writes.refl m 54 56).set (Y.1.length+Z.1.length) le_rfl (by decide)
  have he := ((register (B := B) (I := I) ((write_ne (by decide : 55 ≠ 54)
    m (Y.1.length+Z.1.length)).trans h.old2)).add
    (register ((hw 14 (by omega)).trans h.new2))).assign 55 hs.groups
  have hw' := hw.set (Y.2.length+Z.2.length) (by decide : 54 ≤ 55) (by decide)
  have hh := ((register (B := B) (I := I)
    ((write_ne (by decide : 56 ≠ 55) (write m 54 (Y.1.length+Z.1.length))
      (Y.2.length+Z.2.length)).trans ((write_ne (by decide : 56 ≠ 54) ..).trans h.old3))).add
      (register ((hw' 15 (by omega)).trans h.new3))).assign 56 hs.members
  have hr := ha.seq (he.seq hh)
  refine ⟨_,hr,hw'.set _ (by decide) le_rfl,?_⟩
  simp [write,Function.update,combine]

end DSA.RAM.Grouping
