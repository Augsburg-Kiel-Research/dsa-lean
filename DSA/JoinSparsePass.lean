/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSparseRows
public import DSA.BoxMachineColor

@[expose] public section

/-!
# A greedy pass over the sparse row list

The input contains the actual central records. Each step finds
a legal row among polynomially many candidates and prepends the
new record to the same table. The invariant retains an index for
each previously chosen row, making the cardinality argument
independent of how ties were resolved.
-/

namespace DSA.Join.Pivot.Sparse
open Machine Finset
open Machine.Boxing (Item item)
open scoped Classical

abbrev Cell := Item × ℚ
abbrev Table := List Cell

def baseList (g : Grid) (cs : Table) :=
  0 :: cs.map (fun p => first g (p.2+p.1.1.2.2))

def options (g : Grid) (n : ℕ) (H : ℚ) (cs : Table) :=
  (((baseList g cs).flatMap fun m =>
    (List.range (n+1)).map fun p => floorAt g (m+p))).filter fun x => decide (x+g.1 ≤ H)

def clear (i : Item) (x : ℚ) (v : Cell) :=
  decide (i.1.2.1 ≤ v.1.1.1 ∨ v.1.1.2.1 ≤ i.1.1 ∨ x+i.1.2.2 ≤ v.2 ∨ v.2+v.1.1.2.2 ≤ x)

def choices (qs : List ℚ) (a : Table) (i : Item) :=
  qs.filter fun x => a.all (clear i x)

def place (qs : List ℚ) (a : Table) (i : Item) := (i,(choices qs a i).headD 0) :: a

variable {ι : Type} [Fintype ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {t H : ℚ} {r : Bool} {y : ι → ℚ} {g : Grid} {cs a : Table} {S : Finset ι}

def Stored (X : Instance ι) (tag : ι ↪ ℕ) (S : Finset ι) (z : ι → ℚ) (a : Table) :=
  ∀ p, p ∈ a ↔ ∃ j ∈ S, p = (item X tag j,z j)

omit [Fintype ι] in
theorem clear_iff (i j : ι) (x z : ℚ) :
    clear (item X tag i) x (item X tag j,z) ↔
      (X.Meet i j → x+X.height i ≤ z ∨ z+X.height j ≤ x) := by
  rw [clear,decide_eq_true_iff]
  simp only [item,Instance.Meet]
  constructor
  · rintro (h|h|h) ⟨hl,hu⟩
    · exact False.elim (hu.not_ge h)
    · exact False.elim (hl.not_ge h)
    · exact h
  · intro h
    rcases le_or_gt (X.stop i) (X.start j) with hl|hl
    · exact Or.inl hl
    rcases le_or_gt (X.stop j) (X.start i) with hu|hu
    · exact Or.inr (Or.inl hu)
    exact Or.inr (Or.inr (h ⟨hu,hl⟩))

def Sound (X : Instance ι) (tag : ι ↪ ℕ) (t H : ℚ) (r : Bool) (y : ι → ℚ)
    (g : Grid) (S : Finset ι) (a : Table) : Prop :=
  ∃ k : ι → ℕ, ∃ z : ι → ℚ,
    S ⊆ side X t r ∧ Stored X tag (X.live t ∪ S) z a ∧
    (∀ i ∈ X.live t, z i = y i) ∧
    (∀ i ∈ S, z i = floorAt g (k i)) ∧
    (∀ i ∈ S, z i + X.height i ≤ H) ∧
    (∀ i ∈ S, ∀ j ∈ X.live t ∪ S, i ≠ j → X.Meet i j → Clear X z i j)

theorem init (h : Stored X tag (X.live t) y cs) (g : Grid) (H : ℚ) (r : Bool) :
    Sound X tag t H r y g ∅ cs :=
  ⟨fun _ => 0,y,empty_subset _,by simpa using h,fun _ _ => rfl,by simp,by simp,by simp⟩

theorem done (hs : Sound X tag t H r y g (side X t r) a) (hb : 0 < g.1) (hd : 0 ≤ g.2.2) :
    ∃ z, Stored X tag (X.live t ∪ side X t r) z a ∧ Extension X t H y r z := by
  obtain ⟨k,z,_,hz,hy,hk,ht,hc⟩ := hs
  refine ⟨z,hz,fun i hi => ?_,ht,fun i hi j hj => hc _ hi _ (mem_union_right _ hj),?_⟩
  · rw [hk _ hi,floorAt]
    split <;> positivity
  · intro i hi j hj hm
    have hn : i ≠ j := fun he => outside hi (he.symm ▸ hj)
    simpa only [Clear,hy j hj] using hc _ hi _ (mem_union_left _ hj) hn hm

theorem head_mem {α : Type} {s : List α} {x : α} (h : x ∈ s) (d : α) : s.headD d ∈ s := by
  cases s <;> simp_all

theorem exists_choice
    (A : Palette X t H y r) (ha : A.base = floorAt g)
    (hb : 0 < g.1) (hd : 0 ≤ g.2.2) (he : ∀ i ∈ side X t r, X.height i = g.1)
    (hs : Stored X tag (X.live t) y cs) {i : ι} (hi : i ∈ side X t r) (hn : i ∉ S)
    (hp : ∀ j ∈ S, priority X r j ≤ priority X r i)
    (hv : Sound X tag t H r y g S a) :
    ∃ x, x ∈ choices (options g (Fintype.card ι) H cs) a (item X tag i) := by
  obtain ⟨k,z,hu,hz,hy,hk,_⟩ := hv
  let busy := present X S (sample X r i)
  have hh : busy ⊂ present X (side X t r) (sample X r i) := by
    apply (ssubset_iff_of_subset (filter_subset_filter _ hu)).mpr
    exact ⟨i,mem_filter.mpr ⟨hi,seen _ _ _⟩,fun h => hn (mem_filter.mp h).1⟩
  obtain ⟨m,p,hm,hp',hn',ht,hc⟩ := sparse_index A ha hb hd hi (busy.image k)
    (card_image_le.trans_lt (card_lt_card hh))
  have hm' : m ∈ baseList g cs := by
    rcases hm with hm|⟨j,hj,h⟩
    · simp [baseList,hm]
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,(hs _).mpr ⟨j,hj,rfl⟩,h.symm⟩))
  refine ⟨floorAt g (m+p),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨m,hm',List.mem_map.mpr ⟨p,List.mem_range.mpr
      (Nat.lt_succ_of_le hp'),rfl⟩⟩
  · rw [he i hi] at ht
    exact decide_eq_true ht
  · apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨j,hj,rfl⟩ := (hz v).mp hv
    apply (clear_iff _ _ _ _).mpr
    intro hm
    rcases mem_union.mp hj with hj|hj
    · rw [hy _ hj]
      exact hc j hj hm
    have hne : m+p ≠ k j := by
      exact fun he => hn' (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,earlier hm (hp _ hj)⟩,he.symm⟩)
    rw [hk _ hj,he _ hi,he _ (hu hj)]
    exact (lt_or_gt_of_ne hne).imp (next_le hb hd) (next_le hb hd)

theorem place_sound
    (A : Palette X t H y r) (ha : A.base = floorAt g)
    (hb : 0 < g.1) (hd : 0 ≤ g.2.2) (he : ∀ i ∈ side X t r, X.height i = g.1)
    (hs : Stored X tag (X.live t) y cs) {i : ι} (hi : i ∈ side X t r) (hn : i ∉ S)
    (hp : ∀ j ∈ S, priority X r j ≤ priority X r i)
    (hv : Sound X tag t H r y g S a) :
    Sound X tag t H r y g (insert i S)
      (place (options g (Fintype.card ι) H cs) a (item X tag i)) := by
  let qs := options g (Fintype.card ι) H cs
  let x := (choices qs a (item X tag i)).headD 0
  obtain ⟨_,h⟩ := exists_choice A ha hb hd he hs hi hn hp hv
  obtain ⟨hq,hc⟩ := List.mem_filter.mp (head_mem h 0)
  obtain ⟨hw,ht⟩ := List.mem_filter.mp hq
  obtain ⟨m,_,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨p,_,hm⟩ := List.mem_map.mp hw
  have ht' : x+X.height i ≤ H := by rw [he _ hi]; exact of_decide_eq_true ht
  obtain ⟨k,z,hu,hz,hy,hk,ht,hv⟩ := hv
  let z' (j) := if j = i then x else z j
  have him : i ∉ X.live t ∪ S := by simp [outside hi,hn]
  have hw (j) (hj : j ∈ X.live t ∪ S) : z' j = z j :=
    ite_eq_right (show j ≠ i from fun h => him (h ▸ hj))
  have hi' : z' i = x := by simp [z']
  have hn' (j) (hj : j ∈ X.live t ∪ S) (hm : X.Meet i j) : Clear X z' i j := by
    rw [Clear,hi',hw _ hj]
    exact (clear_iff _ _ _ _).mp
      (List.all_eq_true.mp hc _ ((hz _).mpr ⟨j,hj,rfl⟩)) hm
  have split (j) : j ∈ X.live t ∪ insert i S ↔ j = i ∨ j ∈ X.live t ∪ S := by
    simp
  refine ⟨fun j => if j = i then m+p else k j,z',insert_subset hi hu,?_,?_,?_,?_,?_⟩
  · intro v
    rw [place,List.mem_cons,hz]
    constructor
    · rintro (hh|⟨j,hj,hh⟩)
      · exact ⟨i,(split _).mpr (Or.inl rfl),by rw [hi']; exact hh⟩
      · exact ⟨j,(split _).mpr (Or.inr hj),by rw [hw _ hj]; exact hh⟩
    · rintro ⟨j,hj,rfl⟩
      rcases (split _).mp hj with hh|hh
      · subst j; left; rw [hi']
      · exact Or.inr ⟨j,hh,by rw [hw _ hh]⟩
  · exact fun j hj => (hw _ (mem_union_left _ hj)).trans (hy _ hj)
  · intro j hj
    dsimp only
    rcases mem_insert.mp hj with hh|hh
    · subst j; rw [hi',ite_eq_left rfl]; exact hm.symm
    · have hne : j ≠ i := fun h => hn (h ▸ hh)
      rw [hw _ (mem_union_right _ hh),ite_eq_right hne,hk _ hh]
  · intro j hj
    rcases mem_insert.mp hj with hh|hh
    · subst j; rw [hi']; exact ht'
    · rw [hw _ (mem_union_right _ hh)]; exact ht _ hh
  · intro j hj u hu hne hf
    rcases mem_insert.mp hj with hh|hh
    · subst j
      exact hn' _ (((split _).mp hu).resolve_left hne.symm) hf
    rcases (split _).mp hu with hu|hu
    · subst u; exact (hn' _ (mem_union_right _ hh) (X.meet_symm hf)).symm
    · rw [Clear,hw _ (mem_union_right _ hh),hw _ hu]
      exact hv _ hh _ hu hne hf

theorem fold_sound
    (A : Palette X t H y r) (ha : A.base = floorAt g)
    (hb : 0 < g.1) (hd : 0 ≤ g.2.2) (he : ∀ i ∈ side X t r, X.height i = g.1)
    (hs : Stored X tag (X.live t) y cs) (xs : List ι)
    (hxs : xs.Pairwise fun i j => priority X r i ≤ priority X r j)
    (hn : xs.Nodup) (hs' : ∀ i ∈ xs, i ∈ side X t r) :
    Sound X tag t H r y g xs.toFinset
      ((xs.map (item X tag)).foldl (place (options g (Fintype.card ι) H cs)) cs) := by
  induction xs using List.reverseRecOn with
  | nil => simpa using init hs g H r
  | append_singleton xs i ih =>
    obtain ⟨hxs,_,hp⟩ := List.pairwise_append.mp hxs
    obtain ⟨hn,_,hd'⟩ := List.nodup_append.mp hn
    have hh := ih hxs hn (fun j hj => hs' j (List.mem_append_left _ hj))
    rw [List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil,
      List.toFinset_append,List.toFinset_cons,List.toFinset_nil,union_comm,insert_union,empty_union]
    exact place_sound A ha hb hd he hs (hs' _ (by simp))
      (fun hi => hd' i (List.mem_toFinset.mp hi) i (by simp) rfl)
      (fun j hj => hp _ (List.mem_toFinset.mp hj) _ (by simp)) hh

end DSA.Join.Pivot.Sparse
