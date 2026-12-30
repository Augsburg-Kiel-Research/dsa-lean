/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Splice
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Serializing a timetable with multiplicities

A list of jobs is correct if some enumeration of the index set
prints that list. Jobs with identical fields remain distinct.
In particular, no equality test on job records is required.
-/

namespace DSA.Hardness.Wire

variable {J I α β : Type} {s : List α} {t : List β} {f : J → α} {g : I → β}

def Prints (f : J → α) (s : List α) : Prop :=
  ∃ l : List J, l.Nodup ∧ (∀ j, j ∈ l) ∧ l.map f = s

theorem Prints.map (h : Prints f s) (k : α → β) :
    Prints (fun j => k (f j)) (s.map k) := by
  obtain ⟨l,d,m,rfl⟩ := h
  exact ⟨l,d,m,by simp [Function.comp_def]⟩

theorem Prints.congr (h : Prints f s) {k : J → α} (e : ∀ i, f i = k i) : Prints k s :=
  (funext e : f = k) ▸ h

theorem Prints.equiv (h : Prints f s) (e : J ≃ I) {k : I → α}
    (eq : ∀ j, f j = k (e j)) : Prints k s := by
  obtain ⟨l,d,m,rfl⟩ := h
  refine ⟨l.map e,d.map e.injective,fun i => List.mem_map.mpr ⟨_,m (e.symm i),e.apply_symm_apply _⟩,?_⟩
  rw [List.map_map,show k ∘ e = f from (funext eq).symm]

theorem Prints.index (h : Prints f s) :
    ∃ e : Fin s.length ≃ J, ∀ i, s.get i = f (e i) := by
  obtain ⟨l,d,m,rfl⟩ := h
  have inj : Function.Injective l.get := fun _ _ e => d.get_inj_iff.mp e
  have surj : Function.Surjective l.get := fun j => List.mem_iff_get.mp (m j)
  refine ⟨(finCongr (List.length_map f)).trans (Equiv.ofBijective l.get ⟨inj,surj⟩),?_⟩
  intro i
  simp [List.get_eq_getElem]
  rfl

theorem Prints.range (n : ℕ) : Prints (@Fin.val n) (List.range n) := by
  exact ⟨List.finRange n,List.nodup_finRange n,fun _ => List.mem_finRange _,by simp⟩

theorem Prints.product (h : Prints f s) (k : Prints g t) :
    Prints (fun j : J × I => (f j.1,g j.2)) (s.product t) := by
  obtain ⟨l,d,m,rfl⟩ := h
  obtain ⟨l',d',m',rfl⟩ := k
  refine ⟨l.product l',d.product d',fun _ => List.mem_product.mpr ⟨m _,m' _⟩,?_⟩
  simp [List.product,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem Prints.append {t : List α} {g : I → α} (h : Prints f s) (k : Prints g t) :
    Prints (Sum.elim f g) (s ++ t) := by
  obtain ⟨l,d,m,rfl⟩ := h
  obtain ⟨l',d',m',rfl⟩ := k
  refine ⟨l.map Sum.inl ++ l'.map Sum.inr,?_,?_,?_⟩
  · rw [List.nodup_append']
    refine ⟨d.map Sum.inl_injective,d'.map Sum.inr_injective,?_⟩
    intro x hx hx'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    simp at hx'
  · rintro (j|i) <;> simp [m,m']
  · simp [Function.comp_def]

theorem Prints.select (h : Prints f s) (p : α → Bool) (q : J → Prop)
    (test : ∀ j, p (f j) = true ↔ q j) :
    Prints (fun j : Subtype q => f j.val) (s.filter p) := by
  obtain ⟨l,d,m,rfl⟩ := h
  let L := l.filter (p ∘ f)
  have ok : ∀ j ∈ L, q j := fun j hj => (test j).mp (List.mem_filter.mp hj).2
  refine ⟨L.attachWith q ok,List.nodup_attachWith.mpr (d.filter _),?_,?_⟩
  · intro j
    simp [L,m,test,j.property]
  · rw [List.filter_map]
    simp [L]

abbrev Job := ℕ × ℕ × ℕ
abbrev Item := ℕ × ℕ × ℕ × Bool

def job (P : Prefix J) (j : J) : Job := (P.start j,P.stop j,P.height j)
def item (P : Prefix J) (j : J) : Item := (P.start j,P.stop j,P.height j,P.red j)

end DSA.Hardness.Wire
