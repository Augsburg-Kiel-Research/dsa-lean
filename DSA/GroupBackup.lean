/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStage
public import DSA.BoxRAMArena

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

/-- Boxing uses a local bank of 256 words. The caller saves all but
the scan cursor. Slot 51 of the backup will hold the return pointer. -/
def backup := transfer (.lit 256) (reg 96 + reg 51) (.get (reg 51))

def patch (a k j : ℕ) := j = 51 ∨ (a ≤ j ∧ j < a+k)
def Backed (a : ℕ) (m n : Mem) := ∀ j < 256, j ≠ 51 → n (a+j) = m j

theorem backup_spec (I : Words) (ha : 256 ≤ a) (hb : a ≤ B) (hm : Small B m) (hp : m 96 = a) :
    ∃ n, Runs B I backup m n 770 ∧ Area (patch a 256) m n ∧ Backed a m n := by
  let F (i : ℕ) := a+i
  let G (i : ℕ) := if i = 51 then i else m i
  have hf : Function.Injective F := fun _ _ he => Nat.add_left_cancel he
  have hg (i : ℕ) (hi : i < 256) : G i ≤ B := by unfold G; split <;> first | omega | exact hm _
  have write (u : Mem) (h : Area (moved F 256) m u) (i : ℕ) (hi : i < 256) (e : u 51 = i) :
      Term B I u (reg 96 + reg 51) (F i) ∧ Term B I u (.get (reg 51)) (G i) := by
    have low (j : ℕ) (hj : j < 256) (hj' : j ≠ 51) : u j = m j := by
      apply h
      rintro (rfl|⟨t,_,e⟩)
      · contradiction
      · unfold F at e;omega
    refine ⟨(register ((low 96 (by decide) (by decide)).trans hp)).add (register e),
      (register e).get ?_⟩
    unfold G
    split
    · rename_i hj;rw [hj] at e ⊢;exact e
    · exact low i hi (by assumption)
  obtain ⟨n,hn,hu⟩ := transfer_spec B I F G hf (by unfold F;intros;omega) (ha.trans hb) hg
    (fun _ _ => lit 256) write
  refine ⟨n,hn,hu.area.mono ?_,?_⟩
  · rintro j (rfl|⟨t,ht,e⟩)
    · exact .inl rfl
    · exact .inr (by unfold F at e;omega)
  · intro j hj he
    simpa [F,G,he] using hu.exact j hj

theorem Backed.keep (h : Backed a m n) (e : ∀ i, a ≤ i → i < a+256 → t i = n i) :
    Backed a m t :=
  fun i hi hu => (e _ (by omega) (by omega)).trans (h i hi hu)

theorem Backed.spare (h : Backed a m n) (x : ℕ) : Backed a m (write n (a+51) x) :=
  fun j hj hu => (write_ne (by omega) ..).trans (h j hj hu)

theorem Backed.header (h : Backed a m n) (ha : 256 ≤ a) (hi : i < 256) (x : ℕ) :
    Backed a m (write n i x) := h.keep fun _ _ _ => write_ne (by omega) ..

theorem Backed.small (h : Backed a m n) (hm : Small B n) :
    ∀ i < 256, i ≠ 51 → m i ≤ B := by
  intro i hi he
  rw [← h i hi he]
  exact hm _

end DSA.RAM.Grouping.Bridge
