/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMVisit

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

def slots : List ℕ := [139,140,141,144,145,164,166,167]
def snapshot (m : Mem) := (slots ++ [137]).map m

def savedRecipe : List ℕ → Recipe
  | [] => single (reg 137)
  | j::js => append (single (reg j)) (savedRecipe js)
def saveFrame := make 137 (savedRecipe slots)

def restoreAt : ℕ → List ℕ → Cmd
  | i, [] => set (.lit 137) (entry 137 (.lit i))
  | i, j::js => set (.lit j) (entry 137 (.lit i)) ▷ restoreAt (i+1) js

def restoreFrame := restoreAt 0 slots

def stackSlots (i : ℕ) := i ∈ slots ∨ i = 137
instance (i : ℕ) : Decidable (stackSlots i) := by unfold stackSlots;infer_instance

structure Frozen (B : ℕ) (m t : Mem) : Prop where
  keep : Keep m t
  header : Vector t 137 (snapshot m)
  bounded : ∀ j, stackSlots j → m j ≤ B

theorem Keep.trans (h : Keep m t) (h' : Keep t u) : Keep m u :=
  ⟨h.le.trans h'.le,fun _ hi hj => (h'.same _ hi (hj.trans_le h.le)).trans (h.same _ hi hj)⟩

theorem Frozen.next (h : Frozen B m t) (g' : Grew S t u k)
    (hs : ¬ S 137 := by decide) : Frozen B m u :=
  ⟨h.keep.trans g'.toKeep,g'.vector h.header hs,h.bounded⟩

theorem savedRecipe_spec (hs : ∀ j, stackSlots j → m j ≤ B)
    (hj : ∀ j ∈ xs, j ∈ slots) (I : Words) :
    Describes B I m (savedRecipe xs) ((xs++[137]).map m) := by
  induction xs with
  | nil =>
    exact single_spec (fun t ht => register (ht.vars _ (by decide))) (hs 137 (by decide))
  | cons i xs ih =>
    have hi := hj _ List.mem_cons_self
    have hu : Slot i := by simp [slots] at hi;unfold Slot;omega
    exact (single_spec (fun t ht => register (ht.vars i hu)) (hs i (.inl hi))).append
      (ih fun _ h => hj _ (List.mem_cons_of_mem _ h))

theorem saveFrame_spec (hs : ∀ j, stackSlots j → m j ≤ B) (I : Words) :
    Produces B I saveFrame m 120 (dest 137) (Frozen B m) := by
  have hh := make_spec (d:=137) (savedRecipe_spec (xs:=slots) hs (fun _ h => h) I)
  rw [List.length_map] at hh
  exact hh.weaken (by decide) (fun _ h => h) fun _ gt ht => ⟨gt.toKeep,ht,hs⟩

theorem entryFit (hi : i ≤ 8) : Fit (entry 137 (.lit i)) := by
  have hh : ∀ j : Fin 9, Fit (entry 137 (.lit j.val)) := by decide
  exact hh ⟨i,by omega⟩

theorem restoreAt_spec (hs : ∀ j, stackSlots j → m j ≤ B)
    (hj : ∀ j ∈ xs, j ∈ slots) (hi : i+xs.length ≤ 8)
    (hv : ys.length = i) (hx : Vector t 137 (ys++(xs++[137]).map m)) (I : Words) :
    Produces B I (restoreAt i xs) t (xs.length+1) (fun j => j ∈ xs ∨ j = 137)
      (fun u => ∀ j, j ∈ xs ∨ j = 137 → u j = m j) := by
  induction xs generalizing i ys t with
  | nil =>
    have hh : Term B I t (entry 137 (.lit i)) (m 137) := by
      have hw : i < (ys++(([]:List ℕ)++[137]).map m).length := by simp [hv]
      refine (hx.entry (lit i) hw).eq ?_
      rw [List.getElem_append_right hv.le]
      simp [hv]
    refine (scalar (d:=137) hh (hs _ (by decide)) (by decide) (entryFit (by omega))).weaken
      (by simp) (by unfold dest;tauto) ?_
    intro u hu h j hj
    have he : j = 137 := by simpa using hj
    subst j
    exact h
  | cons j xs ih =>
    have hj' := hj _ List.mem_cons_self
    have hu : Slot j := by simp [slots] at hj';unfold Slot;omega
    have he : j ≠ 137 := by simp [slots] at hj';omega
    rw [List.length_cons] at hi
    have hh : Term B I t (entry 137 (.lit i)) (m j) := by
      have hw : i < (ys++(j::xs++[137]).map m).length := by simp [hv]
      refine (hx.entry (lit i) hw).eq ?_
      rw [List.getElem_append_right hv.le]
      simp [hv]
    rw [restoreAt,List.length_cons]
    refine (scalar (d:=j) hh (hs _ (.inl hj')) hu (entryFit (by omega))).step
      (by simp [dest]) (by omega) ?_
    intro u gu y
    have hx' := gu.vector hx (show ¬dest j 137 from he.symm)
    have hvec : Vector u 137 (ys++[m j]++(xs++[137]).map m) := by
      simpa only [List.append_assoc,List.nil_append,List.cons_append,List.map_cons] using hx'
    have hh := ih (i:=i+1) (fun _ h => hj _ (List.mem_cons_of_mem _ h)) (by omega)
      (by rw [List.length_append,hv];rfl) hvec
    refine hh.weaken (by omega) (by simp only [List.mem_cons];tauto) ?_
    intro v gv hz k hk
    rcases hk with hk|hk
    · rcases List.mem_cons.mp hk with hk|hk
      · subst k
        by_cases hx : j ∈ xs
        · exact hz _ (.inl hx)
        · exact gv.reg y (by simp [hx,he]) hu
      · exact hz _ (.inl hk)
    · exact hz _ (.inr hk)

end DSA.RAM.UnitHeap
