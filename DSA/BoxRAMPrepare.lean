/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMAssemble

@[expose] public section

/-!
# Complete preparation pass at a nonempty recursion node

The machine receives sorted jobs and the inherited labels. Its
first scan obtains the median and both flags. It sorts and removes
duplicates among the selected marks, visits them in priority order
and computes the cohort and gap fields of every current job.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def assemble := takeMarks ▷ seeds ▷ unique ▷ priorities
def assemblyCost (l r : ℕ → ℕ) (W : ℕ) (xs ys : List ℕ) :=
  let u := (seed l r xs ys).length
  keepCost ys.length 2 + (makeCost seedRecipe u + (uniqueCost W u +
    priorityCost (seed l r xs ys).toFinset.card))
def assemblyVars (i : ℕ) := dest 147 i ∨ dest 149 i ∨ uniqueVars i ∨ dest 143 i

theorem assemble_spec (h : Input B W n X l r m)
    (hy : Vector m 141 ys) (hf : Vector m 142 (flags l r xs ys))
    (hl : Labels n xs) (hl' : Labels n ys) (hd : (marks X xs ys).length < 2^d) (I : Words) :
    Produces B I assemble m (assemblyCost l r W xs ys) assemblyVars
      (fun t => Vector t 143 ((codes X d xs ys).map Dispatch.mark)) := by
  let zs := seed l r xs ys
  have hb : ∀ i ∈ zs, i ≤ W := seed_bound h hl hl'
  have hm := Dispatch.ranked_markers h.ranked (h.short hl) (h.short hl')
  unfold assemble assemblyCost assemblyVars
  refine (takeMarks_spec hy hf (h.small hl') I).seq ?_
  intro t ht hv
  have h' := h.preserve ht (by unfold dest;omega)
  refine (seeds_spec h' (ht.vector hf (by decide)) hv hl hl' I).seq ?_
  intro u hu hw
  have he : u 131 = W := (hu.vars _ (by decide) (by decide)).trans h'.width
  refine (unique_spec hw hb he h.space I).seq ?_
  intro v hv hz
  rw [seed_eq h.ranked] at hz
  have hq := priorities_spec hz hd (fun z hz => (hm z hz).2.trans h.space) I
  have hlen : (marks X xs ys).length = zs.toFinset.card := by
    rw [← seed_sorted h.ranked,List.length_map,Finset.length_sort]
  rw [hlen] at hq
  exact hq

def prepare := find ▷ assemble ▷ route

def cost (X : Instance ℕ) (l r : ℕ → ℕ) (W : ℕ) (xs ys : List ℕ) :=
  findCost W xs.length ys.length +
    (assemblyCost l r W xs ys + routeCost W xs.length (marks X xs ys).length)

def touched (i : ℕ) := changes 142 i ∨ assemblyVars i ∨ changes 144 i

structure Ready (X : Instance ℕ) (l r : ℕ → ℕ) (d : ℕ) (xs ys : List ℕ) (t : Mem) : Prop where
  flags : Vector t 142 (UnitHeap.flags l r xs ys)
  marks : Vector t 143 ((codes X d xs ys).map Dispatch.mark)
  routed : Vector t 144 (routes X (codes X d xs ys) xs)

theorem prepare_spec (h : Input B W n X l r m)
    (hx : Vector m 140 xs) (hy : Vector m 141 ys)
    (hl : Labels n xs) (hl' : Labels n ys) (hd : (marks X xs ys).length < 2^d)
    (hn : 0 < xs.length) (hs : 2+2*xs.length+2*ys.length ≤ W) (I : Words) :
    Produces B I prepare m (cost X l r W xs ys) touched (Ready X l r d xs ys) := by
  have hm := Dispatch.ranked_markers h.ranked (h.short hl) (h.short hl')
  have hp := Dispatch.ranked_priority hm hd
  have hcount : (codes X d xs ys).length = (marks X xs ys).length :=
    (Dispatch.priority_perm hd).length_eq
  have hlen : 1+(codes X d xs ys).length+2*xs.length ≤ W := by
    have := marks_length h.ranked xs ys
    omega
  unfold cost prepare touched
  refine (find_spec h hx hy hl hl' hn (by omega) I).seq ?_
  intro t ht hf
  have h' := h.preserve ht (by unfold changes dest;omega)
  refine (assemble_spec h' (ht.vector hy (by decide)) hf hl hl' hd I).seq ?_
  intro u hu hp'
  have h'' := h'.preserve hu (by unfold assemblyVars uniqueVars dest;omega)
  have hx' := hu.vector (ht.vector hx (by decide)) (by unfold assemblyVars uniqueVars dest;omega)
  have hf' := hu.vector hf (by unfold assemblyVars uniqueVars dest;omega)
  have hq := route_spec h'' hx' hl hp' hp hlen I
  rw [hcount] at hq
  exact hq.weaken le_rfl (fun _ h => h) (fun _ hv hy =>
    ⟨hv.vector hf' (by decide),hv.vector hp' (by decide),hy⟩)

end DSA.RAM.UnitHeap
