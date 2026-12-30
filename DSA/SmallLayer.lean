/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallFresh
public import DSA.SmallReserve

@[expose] public section

/-!
# Extending a row assignment at one level

A list r represents the vacancies offered to this call. Repeated names
mean that several rows are available in that box. The pointwise price
charges only the names outside r.
-/
namespace DSA.Box.Fine
open Finset

variable {ι : Type} {X : Instance ι} {b s d e : ℕ} {u v : Ledger ι}
    {r t xs ys : List ι}

def fill (X : Instance ι) (b s : ℕ) (r xs : List ι) : Ledger ι :=
  let k := min (allowance b s) (r.length/2)
  let a := save k (byStart X) (byStop X) xs
  let gs := batchesOf b s k (byStart X) (byStop X) xs
  a.zip r ++ opened gs

variable [DecidableEq ι]

structure Layer (X : Instance ι) (b d : ℕ) (r xs : List ι) (u : Ledger ι) : Prop where
  perm : (jobs u).Perm xs
  owns : ∀ i ∈ names u, i ∈ r ∨ i ∈ xs
  count : ∀ w i, (live X w u).count i ≤ r.count i + (if i ∈ xs then b else 0)
  price : ∀ w, b * ((live X w u).toFinset \ r.toFinset).card ≤ (live X w u).length + d

theorem layer_empty (X : Instance ι) (b d : ℕ) (r : List ι) : Layer X b d r [] [] := by
  constructor <;> simp [jobs,names]

theorem layer_fill (hb : 0 < b) (hs : 0 < s) {m : ℚ}
    (hm : ∀ i ∈ xs, X.Active i m) (h : xs.length ≤ 2*(b*s*s)) (hn : xs.Nodup)
    (hd : allowance b s - min (allowance b s) (r.length/2) ≤ d) :
    Layer X b d r xs (fill X b s r xs) := by
  let k := min (allowance b s) (r.length/2)
  let A := byStart X
  let B := byStop X
  let a := save k A B xs
  let gs := batchesOf b s k A B xs
  have ha : a.length ≤ r.length := (save_len _ _ _ _).trans (by unfold k; omega)
  have he : (a ++ gs.flatten).Perm xs :=
    ((List.Perm.refl a).append (batch_perm hb hs _ _ _ _)).trans (save_perm _ _ _ _)
  have hn' := (List.nodup_append.mp (he.nodup_iff.mpr hn)).2.1
  have hsub (i : ι) (hi : i ∈ gs.flatten) : i ∈ xs :=
    he.mem_iff.mp (List.mem_append_right _ hi)
  have hp : (jobs (a.zip r ++ opened gs)).Perm xs := by
    rw [jobs_add,labels_zip ha,jobs_opened]
    exact he
  refine ⟨hp,?_,?_,?_⟩
  · intro i hi
    change i ∈ names (a.zip r ++ opened gs) at hi
    rw [names_add,List.mem_append] at hi
    exact hi.imp (fun h => (names_zip a r).subset h) (fun h => hsub _ (member_opened _ _ h))
  · intro w i
    change (live X w (a.zip r ++ opened gs)).count i ≤ _
    rw [live_add,List.count_append]
    apply Nat.add_le_add (List.Sublist.count_le i ((live_sub X w _).trans (names_zip a r)))
    apply ((live_sub X w _).count_le i).trans
    apply (fresh_capacity (strips_sized hb s _ _ _ _) hn' i).trans
    split
    · rename_i h
      rw [ite_eq_left (hsub _ h)]
    · exact Nat.zero_le _
  · intro w
    have hu : (live X w (a.zip r ++ opened gs)).toFinset \ r.toFinset ⊆
        (live X w (opened gs)).toFinset := by
      intro i hi
      obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
      rw [live_add,List.toFinset_append] at hi
      exact (mem_union.mp hi).resolve_left fun h => hno (List.mem_toFinset.mpr
        (((live_sub X w _).trans (names_zip a r)).subset (List.mem_toFinset.mp h)))
    apply (Nat.mul_le_mul_left b ((card_le_card hu).trans (fresh_price _ _ _))).trans
    apply (charge_active hb hs k hm h w).trans
    rw [live_length,units_perm _ (show (jobs (fill X b s r xs)).Perm xs from hp)]
    exact Nat.add_le_add_left hd _

theorem Layer.mono (h : Layer X b d r xs u) (hle : d ≤ e) : Layer X b e r xs u :=
  ⟨h.perm,h.owns,h.count,fun w => (h.price w).trans (Nat.add_le_add_left hle _)⟩

theorem Layer.join (h : Layer X b d r xs u) (g : Layer X b e t ys v)
    (hn : (xs++ys).Nodup) : Layer X b (d+e) (r++t) (xs++ys) (u++v) := by
  refine ⟨by rw [jobs_add]; exact h.perm.append g.perm,?_,?_,?_⟩
  · intro i hi
    simp only [names_add,List.mem_append] at hi ⊢
    exact hi.elim (fun hi => by have := h.owns i hi; tauto)
      (fun hi => by have := g.owns i hi; tauto)
  · intro w i
    rw [live_add,List.count_append,List.count_append]
    apply (Nat.add_le_add (h.count w i) (g.count w i)).trans
    by_cases hi : i ∈ xs
    · have hno : i ∉ ys := fun hj => hn.disjoint hi hj
      simp [hi,hno]; omega
    · simp [hi]; split <;> omega
  · intro w
    have hu : (live X w (u++v)).toFinset \ (r++t).toFinset ⊆
        ((live X w u).toFinset \ r.toFinset) ∪ ((live X w v).toFinset \ t.toFinset) := by
      intro i hi
      simp only [mem_sdiff,mem_union,live_add,List.toFinset_append] at hi ⊢
      tauto
    apply (Nat.mul_le_mul_left b ((card_le_card hu).trans (card_union_le _ _))).trans
    rw [Nat.mul_add,live_add,List.length_append]
    have := h.price w
    have := g.price w
    omega

end DSA.Box.Fine
