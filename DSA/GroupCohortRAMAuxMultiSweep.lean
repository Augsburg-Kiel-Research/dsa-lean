/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiStack

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term Box
open scoped DSA.RAM.Block
variable {X : Instance ℕ} {l r row : ℕ → ℕ} {n i j e k x y B w W : ℕ}
    {xs ys zs : List ℕ} {m t u : Mem} {I : Words}

structure Coloring (X : Instance ℕ) (n : ℕ) (row : ℕ → ℕ) : Prop where
  bound : ∀ i < n, row i < n
  peak : ∃ t, ∀ i < n, row i < units (active X t) (List.range n)
  sep : ∀ i < n, ∀ j < n, i ≠ j → X.Meet i j → row i ≠ row j

namespace Events

def Output (X : Instance ℕ) (n : ℕ) (t : Mem) :=
  ∃ row, Coloring X n row ∧ Vector t 224 (fields n row)

def pass := zero 3 ▷ zero 4 ▷ scan 1 (length 132) process ▷
  set (.lit 2) (reg 130) ▷ commit 224

def ordered := order 132 (E.lit 2 * reg 130) (E.lit 2 * reg 131)
  (branch .less (reg 1 % E.lit 2) (E.lit 1)
    (put (E.lit 2 * entry 128 (reg 1 / E.lit 2) + E.lit 1))
    (put (E.lit 2 * entry 129 (reg 1 / E.lit 2))))

theorem turn (hp : (xs ++ e::ys).Perm (List.range (2*n)))
    (ho : (xs ++ e::ys).Pairwise (fun i j => key l r i ≤ key l r j)) :
    Turn l r n (fun a => a ∈ xs) e := by
  obtain ⟨_,hs,ht⟩ := List.pairwise_append.mp ho
  have hn := (List.nodup_append.mp (hp.nodup_iff.mpr List.nodup_range)).2.2
  refine ⟨List.mem_range.mp (hp.mem_iff.mp (by simp)),
    fun h => hn _ h e List.mem_cons_self rfl,fun _ ha => ht _ ha e List.mem_cons_self,?_⟩
  intro a ha hu
  have hm := (List.mem_append.mp (hp.mem_iff.mpr (List.mem_range.mpr ha))).resolve_left hu
  rcases List.mem_cons.mp hm with rfl|hm
  · exact le_rfl
  · exact (List.pairwise_cons.mp hs).1 _ hm

theorem State.step (hs : Space B m w) (hw : 2*n+1 ≤ w) (hn : m 130 = n)
    (h : State m X n (fun a => a ∈ xs) t)
    (ht : Turn l r n (fun a => a ∈ xs) e) (hr : Recover.Ranked X l r)
    (he : Term B I t headEvent e) :
    ∃ u, Runs B I process t u 4 ∧ u 1 = t 1 ∧ State m X n (fun a => a ∈ xs++[e]) u := by
  rw [show (fun a => a ∈ xs++[e]) = mark (fun a => a ∈ xs) e by
    funext a;simp [mark]]
  have ha : (∃ i, e = 2*i) ∨ ∃ i, e = 2*i+1 := by
    by_cases h : e % 2 = 0
    · exact .inl ⟨e/2,by omega⟩
    · exact .inr ⟨e/2,by omega⟩
  rcases ha with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact process_start hs hw hn h ht hr he
  · exact process_stop hs hw hn h ht hr he

theorem pass_spec (h : Input B W n X l r m) (hv : Vector m 132 xs)
    (hp : xs.Perm (List.range (2*n)))
    (ho : xs.Pairwise (fun i j => key l r i ≤ key l r j)) (I : Words) :
    Produces B I pass m (12*n+8) (dest 224) (Output X n) := by
  intro hs
  have hw : 2*n+1 ≤ 12*n+8 := by omega
  have hb := hs.room
  have hl := hp.length_eq.trans List.length_range
  let v := write (write m 3 0) 4 0
  let S := fun j u => u 1 = j ∧ State m X n (fun a => a ∈ xs.take j) u
  have start : State m X n (fun a => a ∈ xs.take 0) v := by
    simp only [List.take_zero, List.not_mem_nil]
    exact ⟨_,_,_,_,initial X n,((Draft.refl _).temp hs _ (by decide)).temp hs _ (by decide),
      (write_ne (by decide) _ _).trans (write_eq ..),write_eq ..,
      fun _ h => False.elim h,by simp [VectorSort.Arr]⟩
  have bound (j) (_ : j ≤ xs.length) (u) (hu : S j u) :
      u 1 = j ∧ Term B I u (length 132) xs.length := by
    obtain ⟨he,_,_,_,_,_,ht⟩ := hu
    exact ⟨he,(ht.draft.toReadOnly.vector hv).length⟩
  have step (j) (hj : j < xs.length) (u) (hu : S j u) :
      ∃ z, Runs B I process u z 4 ∧ z 1 = j ∧ S (j+1) (write z 1 (j+1)) := by
    have hh := (List.take_append_drop j xs).symm
    rw [List.drop_eq_getElem_cons hj] at hh
    have ht := turn (hh ▸ hp : (xs.take j ++ xs[j]::xs.drop (j+1)).Perm (List.range (2*n)))
      (hh ▸ ho : (xs.take j ++ xs[j]::xs.drop (j+1)).Pairwise (fun i j => key l r i ≤ key l r j))
    have he : Term B I u headEvent xs[j] := by
      obtain ⟨hc,_,_,_,_,_,ht⟩ := hu
      exact (ht.draft.toReadOnly.vector hv).entry (register hc) hj
    obtain ⟨z,hz,hz',hg⟩ := hu.2.step hs hw h.count ht h.ranked he
    refine ⟨z,hz,hz'.trans hu.1,write_eq ..,?_⟩
    rw [List.take_succ_eq_append_getElem hj]
    exact hg.tick hs _
  obtain ⟨u,hu,_,hu'⟩ := scanning S bound (by omega) step
    (show S 0 (write v 1 0) from ⟨write_eq ..,start.tick hs _⟩)
  rw [List.take_length] at hu'
  obtain ⟨row,live,free,k,hr,ht⟩ := hu'
  have all (i) (hi : i < n) : 2*i ∈ xs := hp.mem_iff.mpr (List.mem_range.mpr (by omega))
  have hg : Coloring X n row := by
    obtain ⟨t,hh⟩ := hr.peak
    exact ⟨fun i hi => (hr.jobs i (all i hi)).2.trans_le hr.bound,
      ⟨t,fun i hi => (hr.jobs i (all i hi)).2.trans_le hh⟩,
      fun i hi j hj => hr.sep _ (all i hi) _ (all j hj)⟩
  have he := (register (B:=B) (I:=I) ((ht.draft.vars 130 (by decide)).trans h.count)).assign 2
    (by omega)
  have hc : write u 2 n 2 = (fields n row).length := by simp [fields,write_eq]
  have ha : VectorSort.Arr (write u 2 n) (m 0+1) (fields n row) := by
    intro i hi
    have hi' : i < n := by simpa [fields] using hi
    rw [write_ne (by have := hs.start;omega),ht.data _ (all i hi')]
    simp [fields,List.getElem_map,List.getElem_range]
  obtain ⟨z,hz,hz',hx⟩ := seal_spec (I:=I) hs (ht.draft.temp hs _ (by decide)) (d:=224)
    (by decide) hc (by simp [fields];omega) ha
  have ha := (lit (B:=B) (I:=I) (m:=m) 0).assign 3 (by omega)
  have hb := (lit (B:=B) (I:=I) (m:=write m 3 0) 0).assign 4 (by omega)
  exact ⟨_,(ha.seq (hb.seq (hu.seq (he.seq hz)))).weaken (by omega),hz',row,hg,hx⟩

theorem key_bound (h : Input B W n X l r m) (i : ℕ) (hi : i < 2*n) :
    key l r i ≤ 2*W := by
  have := h.cap (i/2) (by omega)
  unfold key
  split <;> omega

theorem ordered_spec (h : Input B W n X l r m) (hw : 2*W ≤ B) (I : Words) :
    Produces B I ordered m (orderCost (2*n) (2*W) 2) (dest 132)
      (fun t => Vector t 132 (VectorSort.indices (key l r) (2*n) (2*W).size)) := by
  let keys := fields (2*n) (key l r)
  have hl : keys.length = 2*n := by simp [keys,fields]
  have hk (i) (hi : i < keys.length) : keys[i] = key l r i := by
    simp [keys,fields,List.getElem_map,List.getElem_range]
  have hv := ((lit (B:=B) (I:=I) (m:=m) 2).mul (register h.count)).eq hl.symm
  rw [← hl]
  refine order_spec hv ?_ (fun t ht =>
    (lit 2).mul (register ((ht.vars 131 (by decide)).trans h.width))) hw hk
    (fun i hi => key_bound h _ (hi.trans_eq hl))
  intro i hi t ht hc _
  rw [hk _ hi]
  have hi' : i/2 < n := by omega
  have hb := (key_bound h _ (hi.trans_eq hl)).trans hw
  have hx := (register (B:=B) (I:=I) hc).div (lit 2) (by decide)
  have hy := ((register (B:=B) (I:=I) hc).mod (lit 2) (by decide)).lt (lit 1)
  unfold key at *
  split at hb
  · rename_i he
    rw [ite_eq_left he]
    exact hy.use (y:=1) he (fill (((lit 2).mul ((ht.vector h.left).field hx hi')).add (lit 1)) hb)
  · rename_i he
    rw [ite_eq_right he]
    exact hy.miss (y:=1) he (fill ((lit 2).mul ((ht.vector h.right).field hx hi')) hb)

end Events

def sweep := Events.ordered ▷ Events.pass
def sweepCost (W n : ℕ) := 128*(n+1)*(W.size+2)

theorem sweep_spec (h : Input B W n X l r m) (hw : 2*W ≤ B) (I : Words) :
    Produces B I sweep m (sweepCost W n) (fun i => i = 132 ∨ i = 224) (Events.Output X n) := by
  apply Produces.weaken (Produces.seq (Events.ordered_spec h hw I) (fun t hg hv =>
    Events.pass_spec (h.preserve hg (by unfold dest;intro i hi hj;omega))
      hv (VectorSort.perm _ _ _) (VectorSort.sorted (Events.key_bound h)) I)) _
      (fun _ hi => hi) (fun _ _ hp => hp)
  have h₁ := sortCost_bound (2*n) (2*W) 2
  have h₂ : (2*W).size ≤ W.size+1 := Nat.size_le.mpr (by
    rw [pow_succ]; have := Nat.lt_size_self W;omega)
  have h₃ := Nat.mul_le_mul_left ((2+48)*(2*n+1)) (Nat.add_le_add_right h₂ 1)
  unfold sortCost tabCost at h₁
  unfold sweepCost
  linarith [Nat.zero_le (n*W.size)]

end DSA.RAM.UnitHeap.Multi
