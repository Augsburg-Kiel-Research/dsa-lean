/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCast

@[expose] public section

/-!
# Updating the simulated frame
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

theorem mem_out {i : ℕ} (h : i < m 12) (j : ℕ) :
    i ≠ cell m j ∧ i ≠ slot m j := by unfold cell slot;omega

theorem cell_sep (m : Mem) (i j : ℕ) : cell m i ≠ slot m j := by unfold cell slot;omega
theorem cell_inj (m : Mem) : Function.Injective (cell m) := by
  intro i j h
  unfold cell at h
  omega
theorem slot_inj (m : Mem) : Function.Injective (slot m) := by
  intro i j h
  unfold slot at h
  omega

theorem Holds.read (h : Holds m s ls t) (hl : Layout B I m) (hu : next m s ≤ m 12)
    (hi : j < I.size) : t.mem (m 14+j) = I[j] := by
  have := hl.range
  have h₁ : m 14+j < m 15 := by omega
  have h₂ : m 14+j < m 12 := by unfold next at hu;omega
  rw [h.saved _ h₂,filled_outside (Or.inl h₁),hl.payload _ hi]

def send (m : Mem) (s : Source) (t : Target) (x : ℤ) :=
  (t.write (next m s) x).put 15 (next m s + 1:ℕ)

theorem Holds.send (h : Holds m s ls t) (hu : next m s < m 12) (x : ℤ) :
    Holds m (s.send x) ls (Embed.send m s t x) := by
  refine ⟨⟨h.start,h.size,h.input,h.bottom,h.zero,h.one,h.two⟩,
    ⟨?_,?_,h.clear,?_⟩,?_,?_,h.cursor⟩
  · intro i hi
    simp [Embed.send,Frame.put,Frame.write,Frame.send,Function.update,filled,next,h.saved _ hi]
  · intro i
    exact (Function.update_of_ne (mem_out hu i).1.symm _ _).trans (h.temp i)
  · intro i
    exact (Function.update_of_ne (mem_out hu i).2.symm _ _).trans (h.log i)
  · intro r
    have hr : dst r ≠ 15 := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = 15 at hh
      omega
    exact (Function.update_of_ne hr _ _).trans (h.reg _)
  · simp [Embed.send,Frame.put,Frame.send,next,Nat.add_assoc]

def record (m : Mem) (ls : List ℕ) (t : Target) (j : ℕ) (x : ℤ) :=
  ((t.write (cell m j) x).write (slot m ls.length) (cell m j)).put 18 (slot m (j::ls).length)

theorem Holds.record (h : Holds m s ls t) (j : ℕ) (x : ℤ) :
    Holds m (s.write j x) (j::ls) (Embed.record m ls t j x) := by
  refine ⟨⟨h.start,h.size,h.input,h.bottom,h.zero,h.one,h.two⟩,
    ⟨?_,?_,?_,?_⟩,?_,h.output,by simp [Embed.record,Frame.put]⟩
  · intro i hi
    exact (Function.update_of_ne (mem_out hi _).2 _ _).trans
      ((Function.update_of_ne (mem_out hi _).1 _ _).trans (h.saved _ hi))
  · intro i
    by_cases he : i = j
    · simp [Embed.record,Frame.put,Frame.write,he,cell_sep]
    · have hne := mt (cell_inj m (a₁:=i) (a₂:=j)) he
      simp [Embed.record,Frame.put,Frame.write,cell_sep,hne,h.temp,he]
  · intro i hi
    simp only [List.mem_cons,not_or] at hi
    simp [Frame.write,hi.1,h.clear _ hi.2]
  · intro i
    by_cases he : i = ls.length
    · simp [Embed.record,Frame.put,Frame.write,he,stack]
    · have hne := mt (slot_inj m (a₁:=i) (a₂:=ls.length)) he
      simp [Embed.record,Frame.put,Frame.write,hne,Ne.symm (cell_sep m j i),h.log,stack,he]
  · intro r
    have hr : dst r ≠ 18 := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = 18 at hh
      omega
    exact (Function.update_of_ne hr _ _).trans (h.reg _)

end DSA.RAM.Embed
