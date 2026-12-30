/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiStorage

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


@[simp] theorem field_len (n : ℕ) (f : ℕ → ℕ) : (fields n f).length = n := by simp [fields]

theorem field_size (h : Vector m d (fields n f)) : Term B I m (length d) n :=
  h.length.eq (field_len _ _)

theorem tab_field (h : Term B I m e n)
    (step : ∀ i < n, ∀ t, ReadOnly m t → Term B I t (reg 1) i → Fills B I c t (f i) j)
    (hd : Slot d := by decide) (he : Fit e := by decide) :
    Produces B I (tab d e c) m (tabCost n j) (dest d) (fun u => Vector u d (fields n f)) := by
  have hh := h.eq (field_len n f).symm
  have hz : Produces B I (tab d e c) m (tabCost (fields n f).length j) (dest d)
      (fun u => Vector u d (fields n f)) := by
    refine tab_spec hh ?_ hd he
    intro i hi t ht hc _
    simp only [fields,List.getElem_map,List.getElem_range]
    exact step i (by simpa using hi) _ ht (register hc)
  rwa [field_len] at hz

def simple (d : ℕ) (e : E) := tab d (reg 193) (put e)

theorem simple_spec (hn : m 193 = n)
    (step : ∀ i < n, ∀ t, ReadOnly m t → Term B I t (reg 1) i → Term B I t e (f i))
    (hb : ∀ i < n, f i ≤ B)
    (hd : Slot d := by decide) (he : Fit e := by decide) :
    Produces B I (simple d e) m (tabCost n 1) (dest d) (fun u => Vector u d (fields n f)) :=
  tab_field (register hn) (fun i hi t ht hc => fill (step i hi t ht hc) (hb i hi) he) hd

theorem alias_spec (hx : Vector m a xs) (B : ℕ) (I : Words)
    (hd : Slot d := by decide) (ha : Fit (reg a) := by decide) :
    Produces B I (copyPtr a d) m 1 (dest d) (fun u => u d = m a ∧ Vector u d xs) := by
  intro hs
  have hb : m a ≤ B := by have := hx.view.hi;have := hs.room;omega
  obtain ⟨t,he,hg,hu⟩ := scalar (register (B:=B) (I:=I) (rfl : m a = m a)) hb hd ha hs
  refine ⟨t,he,hg,hu,hd,?_⟩
  rw [hu]
  exact hg.toKeep.slice hx.view

theorem append_spec (hx : Vector m a (fields x f)) (hy : Vector m y (fields n g))
    (hw : ∀ i < x, f i ≤ B) (hw' : ∀ i < n, g i ≤ B) (I : Words)
    (hd : Slot d := by decide) (he : Fit (length a + length y) := by decide)
    (hf : ((append (vector a) (vector y)).part (reg 1)).fit = true := by decide) :
    Produces B I (paste a y d) m (tabCost (x+n) 2) (dest d)
      (fun u => Vector u d (fields (x+n) (front x f g))) := by
  have hh {l : ℕ} {v : ℕ → ℕ} (h : ∀ i < l, v i ≤ B) : ∀ i ∈ fields l v, i ≤ B := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h _ (List.mem_range.mp hj)
  have ht := paste_spec hx hy (hh hw) (hh hw') I hd he hf
  rw [field_len,field_len] at ht
  rw [fields_front]
  exact ht

theorem Bounds.left (h : Bounds D) (A : Deck W) : ∀ i < A.size, A.l i ≤ B :=
  fun i hi => (A.cap i hi).1.le.trans h.wb

theorem Bounds.right (h : Bounds D) (A : Deck W) : ∀ i < A.size, A.r i ≤ B :=
  fun i hi => (A.cap i hi).2.trans h.wb

def SlotRange (a d : ℕ) (i : ℕ) := a ≤ i ∧ i ≤ d
instance (a d i : ℕ) : Decidable (SlotRange a d i) := by unfold SlotRange;infer_instance

end DSA.RAM.UnitHeap.Multi
