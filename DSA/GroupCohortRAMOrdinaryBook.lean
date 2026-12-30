/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryMarks

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


variable {bs cs : List Key} {p q : ℕ}

theorem Prior.anti {x y : Key} (h : Prior x y) (g : Prior y x) : x = y := by
  unfold Prior at *
  apply Prod.ext <;> omega

theorem Prior.self (x : Key) : Prior x x := .inr ⟨rfl,le_rfl⟩

def same (D : Data ι B) (a : ι) (p q : ℕ) := p = D.group a + 1 ∧ q = D.index a

instance (D : Data ι B) (a : ι) (p q : ℕ) : Decidable (same D a p q) :=
  by unfold same; infer_instance

structure Pages (D : Data ι B) (ys : List ι) (bs : List Key) (p q : ℕ) : Prop where
  nodup : bs.Nodup
  size : bs.length ≤ ys.length
  keys : ∀ k, k ∈ bs ↔ ∃ i ∈ ys, D.key i = k
  last : (p = 0 ∧ ys = []) ∨ ∃ i ∈ ys, same D i p q ∧
    (∀ j ∈ ys, Prior (D.key j) (D.key i)) ∧ ∃ hl : 0 < bs.length, bs[bs.length-1] = D.key i

def extend (D : Data ι B) (a : ι) (bs : List Key) (p q : ℕ) :=
  if same D a p q then bs else bs++[D.key a]

theorem Pages.repeat (h : Pages D ys bs p q) (he : D.xs = ys ++ a::zs) :
    same D a p q ↔ D.key a ∈ bs := by
  rw [h.keys]
  rcases h.last with ⟨rfl,rfl⟩|⟨i,hi,⟨hp,hq⟩,hl,_⟩
  · simp [same]
  have hs := D.ordered
  rw [he] at hs
  have hh := (List.pairwise_append.mp hs).2.2 i hi a List.mem_cons_self
  constructor
  · rintro ⟨hp',hq'⟩
    exact ⟨i,hi,Prod.ext (by change D.group i = D.group a;omega)
      (by change D.index i = D.index a;omega)⟩
  · rintro ⟨j,hj,hj'⟩
    have hu := hl j hj
    rw [hj'] at hu
    have hv := hh.anti hu
    have h₁ : D.group i = D.group a := congrArg Prod.fst hv
    have h₂ : D.index i = D.index a := congrArg Prod.snd hv
    exact ⟨by omega,by omega⟩

theorem Pages.end_key (h : Pages D ys bs p q) (a : ι) :
    let cs := extend D a bs p q
    ∃ hl : 0 < cs.length, cs[cs.length-1] = D.key a := by
  simp only [extend]
  split
  next hh =>
    obtain ⟨hp',hq'⟩ := hh
    rcases h.last with ⟨hp,_⟩|⟨i,_,⟨hp,hq⟩,_,hl,hk⟩
    · omega
    exact ⟨hl,hk.trans (Prod.ext (by change D.group i = D.group a;omega)
      (by change D.index i = D.index a;omega))⟩
  · exact ⟨by simp,by simp⟩

theorem Pages.add (h : Pages D ys bs p q) (he : D.xs = ys ++ a::zs) :
    Pages D (ys++[a]) (extend D a bs p q) (D.group a+1) (D.index a) := by
  have hh := D.ordered
  rw [he] at hh
  have hf := (List.pairwise_append.mp hh).2.2
  have hs := h.size
  constructor
  · unfold extend
    split
    · exact h.nodup
    next hn =>
      refine List.nodup_append.mpr ⟨h.nodup,by simp,?_⟩
      intro i hi j hj hij
      rw [List.mem_singleton.mp hj] at hij
      exact hn ((h.repeat he).mpr (hij ▸ hi))
  · unfold extend
    split <;> simp <;> omega
  · intro k
    unfold extend
    split
    next ha =>
      rw [h.keys]
      have hv := (h.keys _).mp ((h.repeat he).mp ha)
      constructor
      · exact fun ⟨i,hi,hk⟩ => ⟨i,List.mem_append_left _ hi,hk⟩
      · rintro ⟨i,hi,rfl⟩
        rcases List.mem_append.mp hi with hi|hi
        · exact ⟨i,hi,rfl⟩
        rw [List.mem_singleton.mp hi]
        exact hv
    · rw [List.mem_append,h.keys,List.mem_singleton]
      simp only [List.mem_append,List.mem_singleton]
      constructor
      · rintro (⟨i,hi,hk⟩|rfl)
        · exact ⟨i,.inl hi,hk⟩
        · exact ⟨a,.inr rfl,rfl⟩
      · rintro ⟨i,hi|rfl,rfl⟩
        · exact .inl ⟨i,hi,rfl⟩
        · exact .inr rfl
  · refine .inr ⟨a,by simp,⟨rfl,rfl⟩,?_,h.end_key _⟩
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hf i hi a List.mem_cons_self
    · rw [List.mem_singleton.mp hi]
      exact Prior.self _

theorem earlier {l : ℕ} (hl : l < bs.length) :
    ∃ h : l < (extend D a bs p q).length, (extend D a bs p q)[l] = bs[l] := by
  unfold extend
  split
  · exact ⟨hl,rfl⟩
  · exact ⟨by simp;omega,List.getElem_append_left hl⟩

structure BoxAt (D : Data ι B) (t : Mem) (i : ℕ) (b : Key) : Prop where
  start : Code D.w (D.left D.xs b.1) (t (loc 12 i))
  stop : Code D.w (D.right D.xs b.1) (t (loc 13 i))
  height : Code D.s D.H (t (loc 14 i))

structure Book (D : Data ι B) (bs : List Key) (t : Mem) : Prop where
  length : t 5 = bs.length
  boxes : ∀ i (hi : i < bs.length), BoxAt D t i bs[i]

theorem Book.write (h : Book D bs t) (v : ℕ) (h₁ : j ≠ 5)
    (h₂ : ∀ i, j ≠ loc 12 i ∧ j ≠ loc 13 i ∧ j ≠ loc 14 i) :
    Book D bs (Exact.write t j v) := by
  refine ⟨(write_ne h₁.symm _ _).trans h.length,?_⟩
  intro i hi
  obtain ⟨hl,hr,hh⟩ := h.boxes i hi
  constructor <;> simp only [write_ne (h₂ i).1.symm,write_ne (h₂ i).2.1.symm,
    write_ne (h₂ i).2.2.symm] <;> assumption

theorem Book.tick (h : Book D bs t) (v : ℕ) (h₁ : j ≠ 5) (h₂ : j < 128) :
    Book D bs (Exact.write t j v) := h.write v h₁ (by intros;unfold loc;omega)

end DSA.RAM.Grouping.Catalogue
