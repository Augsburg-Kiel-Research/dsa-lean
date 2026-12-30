/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallLevels

@[expose] public section

/-!
# A uniform bound on unused rows

In the small-vacancy case each level adds at most 4bs. With at least
8bs free places per level, no level has positive net loss. The two
cases preserve the same bound 12bs times the number of levels.
-/
namespace DSA.Box.Fine
open Finset

def cap (b s : ℕ) := 3 * allowance b s * levels (b*s*s)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s d e : ℕ}
    {a u v : Ledger ι} {xs ys : List ι}

theorem Layer.attach {z : ℚ} (h : Layer X b d (vacant b (live X z a)) xs u)
    (ha : Valid X b e a) (hd : ∀ i ∈ xs, i ∉ jobs a)
    (hu : ∀ w i, i ∈ xs → X.Active i w → live X w a = live X z a)
    (hs : (vacant b (live X z a)).length + d ≤ e) :
    Valid X b e (a++u) := by
  constructor
  · intro i hi
    rw [names_add,List.mem_append] at hi
    rw [jobs_add,List.mem_append]
    rcases hi with hi | hi
    · exact Or.inl (ha.named i hi)
    rcases h.owns i hi with hi | hi
    · exact Or.inl (ha.named i ((live_sub X z a).subset (vacant_sub _ _ hi)))
    · exact Or.inr (h.perm.mem_iff.mpr hi)
  intro w
  rw [live_add]
  by_cases he : live X w u = []
  · rw [he,List.append_nil]
    exact ha.load _
  have hx : 0 < units (active X w) xs := by
    rw [← units_perm _ h.perm,← live_length]
    exact List.length_pos_iff.mpr he
  obtain ⟨i,hi,hx⟩ := units_pos.mp hx
  rw [hu w i hi (of_decide_eq_true hx)]
  let old := live X z a
  let new := live X w u
  let r := vacant b old
  have ht : Tight b e old := ha.load z
  have hd' (j : ι) (hj : j ∈ xs) : j ∉ old :=
    fun h => hd j hj (ha.named j ((live_sub X z a).subset h))
  constructor
  · intro j
    rw [List.count_append]
    have hn : new.count j ≤ r.count j + (if j ∈ xs then b else 0) := h.count w j
    have hc : r.count j ≤ b - old.count j := vacant_count _ _ _
    change old.count j + new.count j ≤ b
    split at hn
    · rename_i hj
      have h₀ : old.count j = 0 := List.count_eq_zero.mpr (hd' j hj)
      have h₁ : r.count j = 0 := List.count_eq_zero.mpr
        (fun h => hd' j hj (vacant_sub _ _ h))
      omega
    · have := ht.1 j
      omega
  · change b * (old++new).toFinset.card ≤ (old++new).length + e
    rw [List.toFinset_append,List.length_append]
    have hsub : old.toFinset ∪ new.toFinset ⊆ old.toFinset ∪ (new.toFinset \ r.toFinset) := by
      intro i hi
      by_cases hh : i ∈ old.toFinset
      · exact mem_union_left _ hh
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left hh,fun h =>
        hh (List.mem_toFinset.mpr (vacant_sub _ _ (List.mem_toFinset.mp h)))⟩)
    apply (Nat.mul_le_mul_left b ((card_le_card hsub).trans (card_union_le _ _))).trans
    rw [Nat.mul_add]
    have hp : b * (new.toFinset \ r.toFinset).card ≤ new.length + d := h.price w
    have hv : r.length + old.length = b * old.toFinset.card := vacant_length ht
    change r.length + d ≤ e at hs
    omega

theorem layers_valid (hb : 0 < b) (hs : 0 < s) {ms : List ℚ} {z : ℚ}
    (hn : (balanced X b s (levels (b*s*s)) ms xs).residual.Nodup)
    (ha : Valid X b (cap b s) a)
    (hd : ∀ i ∈ xs, i ∉ jobs a)
    (hu : ∀ w i, i ∈ xs → X.Active i w → live X w a = live X z a) :
    let r := vacant b (live X z a)
    let L := levels (b*s*s)
    let out := layers X b s L ms xs r
    (jobs out).Perm (balanced X b s L ms xs).residual ∧ Valid X b (cap b s) (a++out) := by
  let L := levels (b*s*s)
  let r := vacant b (live X z a)
  have he (d : ℕ) (h : allowance b s ≤ d ∨ 2 * allowance b s * L ≤ r.length)
      (hle : r.length + d*L ≤ cap b s) :
      let out := layers X b s L ms xs r
      (jobs out).Perm (balanced X b s L ms xs).residual ∧ Valid X b (cap b s) (a++out) := by
    have hl := layers_spec hb hs L ms hn h
    exact ⟨hl.perm,hl.attach ha (fun i hi => hd i (residual_subset X hb hs _ _ xs hi))
      (fun w i hi => hu w i (residual_subset X hb hs _ _ xs hi)) hle⟩
  rcases le_total (2 * allowance b s * L) r.length with hr | hr
  · apply he 0 (Or.inr hr)
    have h := ha.load z
    have hv : r.length + (live X z a).length = b*(live X z a).toFinset.card := vacant_length h
    have := h.2
    omega
  · apply he (allowance b s) (Or.inl le_rfl)
    apply (Nat.add_le_add_right hr _).trans
    unfold cap L
    exact le_of_eq (by ring)

theorem Valid.perm (h : Valid X b e u) (hp : u.Perm v) : Valid X b e v := by
  constructor
  · intro i hi
    exact (hp.map Prod.fst).mem_iff.mp (h.named i ((hp.map Prod.snd).mem_iff.mpr hi))
  · intro t
    have he : (live X t u).Perm (live X t v) :=
      (hp.filter (fun r : ι × ι => active X t r.1)).map Prod.snd
    have ht := h.load t
    unfold Tight at ht ⊢
    have hs : (live X t u).toFinset = (live X t v).toFinset := by
      ext i
      exact List.mem_toFinset.trans (he.mem_iff.trans List.mem_toFinset.symm)
    rw [← he.length_eq,← hs]
    exact ⟨fun i => (he.count_eq i).symm.le.trans (ht.1 i),ht.2⟩

theorem Valid.join (h : Valid X b d u) (g : Valid X b e v)
    (hd : (jobs u).Disjoint (jobs v)) : Valid X b (d+e) (u++v) := by
  constructor
  · intro i hi
    rw [names_add,List.mem_append] at hi
    rw [jobs_add,List.mem_append]
    exact hi.imp (h.named i) (g.named i)
  intro t
  rw [live_add]
  have hu := h.load t
  have hv := g.load t
  constructor
  · intro i
    rw [List.count_append]
    by_cases hi : i ∈ live X t u
    · rw [List.count_eq_zero.mpr (show i ∉ live X t v from fun hj =>
        hd (h.named _ ((live_sub _ _ _).subset hi)) (g.named _ ((live_sub _ _ _).subset hj))),add_zero]
      exact hu.1 i
    rw [List.count_eq_zero.mpr hi,zero_add]
    exact hv.1 i
  · rw [List.toFinset_append,List.length_append]
    apply (Nat.mul_le_mul_left b (card_union_le _ _)).trans
    rw [Nat.mul_add]
    have := hu.2
    have := hv.2
    omega

end DSA.Box.Fine
