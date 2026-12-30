/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupBuffer

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

variable {ys zs : List ℕ} {num den : ℕ → ℕ} {u : Mem}

def target (p : D.Group) (zs : List ℕ) (d i : ℕ) :=
  loc d (if hi : i < zs.length then D.tag (old p zs[i]) else D.n+i)

theorem code_len (num den : ℕ → ℕ) (zs : List ℕ) :
    (encode num den zs).length = 3*zs.length := by
  induction zs with
  | nil => simp [encode]
  | cons i zs ih =>
    simp only [encode,List.flatMap_cons,List.length_cons,List.length_nil,List.length_append] at *
    omega

theorem code_read (num den : ℕ → ℕ) (hi : i < zs.length) :
    (encode num den zs)[3*i]'(by rw [code_len];omega) = zs[i] ∧
    (encode num den zs)[3*i+1]'(by rw [code_len];omega) = num zs[i] ∧
    (encode num den zs)[3*i+2]'(by rw [code_len];omega) = den zs[i] := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ i => exact ih (by simpa using hi : i < zs.length)

def Order (p : D.Group) (zs : List ℕ) := zs.Perm (List.range p.members.length)

theorem Order.length (h : Order p zs) : zs.length = p.members.length :=
  h.length_eq.trans List.length_range

theorem Order.lt (h : Order p zs) (hi : i < zs.length) : zs[i] < p.members.length :=
  List.mem_range.mp (h.mem_iff.mp (List.getElem_mem hi))

theorem Order.injective (h : Order p zs) (d : ℕ) : Function.Injective (target p zs d) := by
  intro i j he
  unfold target at he
  have hh := loc_unique d he
  split_ifs at hh with hi hj hj
  · have hn := h.nodup_iff.mpr List.nodup_range
    rw [old_get (h.lt hi),old_get (h.lt hj)] at hh
    exact hn.getElem_inj_iff.mp (p.nodup.getElem_inj_iff.mp (D.tag.injective hh))
  · have := D.tags (old p zs[i]);omega
  · have := D.tags (old p zs[j]);omega
  · omega

def changes (p : D.Group) (d j : ℕ) :=
  j = 51 ∨ ∃ u ∈ p.members, j = loc d (D.tag u)

theorem changed (p : D.Group) (d : ℕ) (h : Area (moved (target p zs d) zs.length) m n) :
    Area (changes p d) m n := by
  apply h.mono
  rintro j (h|⟨i,hi,rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨_,old_mem p zs[i],by rw [target,dite_eq_left hi]⟩

theorem changes.allow (p : D.Group) (hd : d = 10 ∨ d = 11)
    (h : Area (changes p d) m n) : Area (footprint D p.label) m n := by
  apply h.mono
  rintro j (rfl|⟨u,hu,rfl⟩)
  · exact .inl (by unfold side;decide)
  · exact .inr (.inr ⟨_,_,hd,p.mem.mp hu,rfl⟩)

theorem changes.reg (p : D.Group) (d : ℕ) (hi : i < 128) (he : i ≠ 51) :
    ¬ changes p d i := by
  rintro (e|⟨u,hu,e⟩)
  · omega
  · unfold loc at e;omega

theorem changes.col (p : D.Group) (hd : d < 32) (hk : k < 32) (he : k ≠ d) (i : ℕ) :
    ¬ changes p d (loc k i) := by
  rintro (e|⟨u,hu,e⟩) <;> unfold loc at * <;> omega

theorem changes.high (p : D.Group) (hd : d < 32) (hi : D.a ≤ i) :
    ¬ changes p d i := by
  rintro (e|⟨u,hu,rfl⟩)
  · have := D.low_addr;omega
  · exact (D.before hd (D.tags u)).not_ge hi

def piece (j : ℕ) := E.get (E.get (reg 96 + E.lit 51) + (E.lit 3 * reg 51 + E.lit j))
def scatter (d j : ℕ) :=
  transfer (reg 17) (addr d (.get (addr 15 (reg 16 + piece 0)))) (piece j)

end DSA.RAM.Grouping.Bridge
