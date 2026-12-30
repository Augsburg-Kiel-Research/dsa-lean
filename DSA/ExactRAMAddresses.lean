/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMMinimum

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r q j : ℕ} {R : Rows} {m t : Mem} {I : Words}
    {T : ℕ → ℕ → ℕ} {qs : ℕ → ℕ} {y : Fin n → ℕ}

def Covered (R : Rows) (i : Fin n) (r j : ℕ) :=
  (∃ s ≤ R.N, r < s ∧ R.Here i s) ∨ ∃ k < j, R.At i r k

def Known (R : Rows) (y : Fin n → ℕ) (r j : ℕ) (m : Mem) :=
  ∀ i, Covered R i r j → m (bottom (i.val+1)) = y i

theorem Known.stable {l : ℕ} (h : Known R y r j m) (g : Keep l m t) : Known R y r j t := by
  intro i hi
  rw [g.after _ (by unfold bottom;omega),h _ hi]

theorem Known.save (h : Known R y r j m) (d : R.Encodes y r q) (hj : j < R.K) :
    Known R y r (j+1) (write m (bottom (R.id r j)) (digit R.K q j)) := by
  intro i hi
  by_cases he : R.id r j = i.val+1
  · rw [he,write_eq]
    exact d i j ⟨hj,he⟩
  rw [write_ne (by unfold bottom;omega)]
  apply h
  rcases hi with u | ⟨k,hk,hv⟩
  · exact .inl u
  have hn : k ≠ j := by rintro rfl; exact he hv.2
  exact .inr ⟨k,by omega,hv⟩

theorem Known.drop (h : Known R y r R.K m) (hr : 0 < r) : Known R y (r-1) 0 m := by
  intro i hi
  apply h
  rcases hi with ⟨s,hs,hh,j,hj⟩ | ⟨k,hk,_⟩
  · by_cases he : s = r
    · subst s; exact .inr ⟨j,hj.1,hj⟩
    exact .inl ⟨s,hs,by omega,j,hj⟩
  omega

theorem Env.address (h : Env R n m) (i a : ℕ) : Env R n (write m (bottom i) a) := by
  refine ⟨h.toConfig.copy (fun j hj => write_ne (by unfold bottom;omega) _ _),?_⟩
  intro r hr j hj
  rw [write_ne (by unfold bottom slot;omega),write_ne (by unfold bottom slot;omega)]
  exact h.stream _ hr _ hj

theorem Stored.address (h : Stored R T m) (i a : ℕ) : Stored R T (write m (bottom i) a) := by
  intro s hs q hq
  rw [write_ne (by unfold bottom cell;omega),h s hs q hq]

structure Stage (R : Rows) (n r q : ℕ) (T : ℕ → ℕ → ℕ) (m : Mem) : Prop where
  env : Env R n m
  stored : Stored R T m
  row : m 7 = r
  state : m 8 = q

theorem Stage.stable (h : Stage R n r q T m) (g : Keep 9 m t) : Stage R n r q T t :=
  ⟨h.env.stable g,h.stored.stable g,(g.before _ (by decide)).trans h.row,
    (g.before _ (by decide)).trans h.state⟩

theorem Stage.address (h : Stage R n r q T m) (i a : ℕ) :
    Stage R n r q T (write m (bottom i) a) :=
  ⟨h.env.address ..,h.stored.address _ _,by rw [write_ne (by unfold bottom;omega),h.row],
    by rw [write_ne (by unfold bottom;omega),h.state]⟩

def copyDigit := set (adr (tag (reg 7) (reg 9))) (digitAt (reg 8) (reg 9))
def copyRow := scan 9 (reg 0) copyDigit
def copyCost (K : ℕ) := 1+(K*(1+1+1)+1)

theorem copy_row (e : Enough B R n) (h : Stage R n r q T m) (hr : r ≤ R.N)
    (d : R.Encodes y r q) (hk : Known R y r 0 m) :
    ∃ t, Runs B I copyRow m t (copyCost R.K) ∧ Stage R n r q T t ∧ Known R y r R.K t := by
  let A (j : ℕ) (t : Mem) := Stage R n r q T t ∧ t 9 = j ∧ Known R y r j t
  have hw (m : Mem) (i : ℕ) := Keep.write (l := 9) m 9 i
  have hi : A 0 (write m 9 0) :=
    ⟨h.stable (hw _ _),write_eq ..,hk.stable (hw _ _)⟩
  have hb (j : ℕ) (_ : j ≤ R.K) (t : Mem) (ht : A j t) :
      t 9 = j ∧ Term B I t (reg 0) R.K := ⟨ht.2.1,register ht.1.env.count⟩
  have hg (j : ℕ) (hj : j < R.K) (t : Mem) (ht : A j t) :
      ∃ v, Runs B I copyDigit t v 1 ∧ v 9 = j ∧ A (j+1) (write v 9 (j+1)) := by
    have hu := register (B := B) (I := I) ht.2.1
    have ha := ((register ht.1.row).id_term hu ht.1.env hr hj).bottom_term
    have hd := (register ht.1.state).digit_term hu ht.1.env.toConfig e hj
    have hs := ha.save hd ((Nat.mod_lt _ (rad_pos R.K)).le.trans e.base)
    refine ⟨_,hs,?_,(ht.1.address _ _).stable (hw _ _),write_eq ..,
      (ht.2.2.save d hj).stable (hw _ _)⟩
    rw [write_ne (by unfold bottom;omega),ht.2.1]
  obtain ⟨u,hu,ha,_,hf⟩ := scanning A hb e.count hg hi
  exact ⟨_,hu,ha,hf⟩

end DSA.RAM.Exact
