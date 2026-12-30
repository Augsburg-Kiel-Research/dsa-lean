/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiPlace
public import DSA.GroupCohortRAMAuxMultiScale

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Box
variable {X Y Z : Instance ℕ} {n i j k b s W B : ℕ}
    {xs ys zs as bs : List ℕ} {u v : ℚ} {t : ℚ}
    {f g l r row : ℕ → ℕ} {a d : ℕ → ℚ}

structure Deck (W : ℕ) where
  size : ℕ
  X : Instance ℕ
  l : ℕ → ℕ
  r : ℕ → ℕ
  ranked : Recover.Ranked X l r
  cap : ∀ i < size, l i < W ∧ r i ≤ W

def front {α : Type} (k : ℕ) (f g : ℕ → α) (i : ℕ) := if i < k then f i else g (i-k)
def extend (k : ℕ) (ys : List ℕ) := List.range k ++ ys.map (k+·)

theorem fields_front (f g : ℕ → ℕ) (k n : ℕ) :
    fields (k+n) (front k f g) = fields k f ++ fields n g := by
  unfold fields
  rw [List.range_add,List.map_append,List.map_map]
  apply congrArg₂ (· ++ ·)
  · apply List.map_congr_left
    intro i hi
    simp [front,List.mem_range.mp hi]
  · apply List.map_congr_left
    intro i hi
    simp [front]

theorem extend_labels (h : Labels n ys) : Labels (k+n) (extend k ys) := by
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · have := List.mem_range.mp hi;omega
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have := h _ hj
  omega

theorem extend_nodup (k : ℕ) (h : ys.Nodup) : (extend k ys).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range,h.map (by intro i j he;exact Nat.add_left_cancel he),?_⟩
  intro i hi j hj he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  omega

theorem extend_length (k : ℕ) (ys : List ℕ) : (extend k ys).length = k+ys.length := by
  simp [extend]

def Deck.add (A C : Deck W) : Deck W where
  size := A.size + C.size
  X := {
    start := front A.size A.X.start C.X.start
    stop := front A.size A.X.stop C.X.stop
    height := fun _ => 1
    pos := fun _ => zero_lt_one
    valid := by
      intro i
      unfold front
      split
      · exact A.X.valid _
      · exact C.X.valid _ }
  l := front A.size A.l C.l
  r := front A.size A.r C.r
  ranked := by
    constructor <;> intro i <;>
      simp only [front,A.ranked.start,C.ranked.start,A.ranked.stop,C.ranked.stop] <;> split <;> rfl
  cap := by
    intro i hi
    unfold front
    split
    · exact A.cap _ (by assumption)
    · exact C.cap _ (by omega)

theorem Deck.left (A C : Deck W) (hi : i < A.size) :
    (A.add C).X.Active i t ↔ A.X.Active i t := by simp [Instance.Active,add,front,hi]

theorem Deck.right (A C : Deck W) (i : ℕ) :
    (A.add C).X.Active (A.size+i) t ↔ C.X.Active i t := by simp [Instance.Active,add,front]

def Deck.bill (A : Deck W) (u t : ℚ) := costAt A.X u (List.range A.size) t

theorem Deck.cost (A C : Deck W) (ys : List ℕ) (u t : ℚ) :
    costAt (A.add C).X u (extend A.size ys) t =
      A.bill u t + costAt C.X u ys t := by
  have hl : units (active (A.add C).X t) (List.range A.size) =
      units (active A.X t) (List.range A.size) := by
    apply congrArg List.length
    apply List.filter_congr
    intro i hi
    simp [active,A.left C (List.mem_range.mp hi)]
  have hr : units (active (A.add C).X t) (ys.map (A.size+·)) = units (active C.X t) ys := by
    rw [units,units,List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    simp [active,A.right C]
  unfold extend bill costAt
  rw [units_append,hl,hr,Nat.cast_add,mul_add]

theorem Deck.bill_add (A C : Deck W) (u t : ℚ) :
    (A.add C).bill u t = A.bill u t + C.bill u t := by
  change costAt _ _ (List.range (A.size+C.size)) _ = _
  rw [List.range_add]
  exact A.cost C _ _ _

theorem Place.add {A C : Deck W} {f' : ℕ → ℕ} {a' : ℕ → ℚ}
    (h : Place X A.X xs (List.range A.size) u f a) (hc : Place X C.X ys bs u g d)
    (hp : (xs++ys).Perm zs)
    (hl : ∀ i ∈ xs, f' i = f i ∧ a' i = a i)
    (hr : ∀ i ∈ ys, f' i = A.size + g i ∧ a' i = d i) :
    Place X (A.add C).X zs (extend A.size bs) u f' a' := by
  have cases' (i) (hi : i ∈ zs) := List.mem_append.mp (hp.mem_iff.mpr hi)
  have size (i) (hi : i ∈ xs) := List.mem_range.mp (h.index i hi)
  constructor
  · intro i hi
    rcases cases' i hi with hi|hi
    · rw [(hl _ hi).1]
      exact List.mem_append_left _ (h.index _ hi)
    · rw [(hr _ hi).1]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hc.index _ hi,rfl⟩)
  · intro i hi t ht
    rcases cases' i hi with hi|hi
    · rw [(hl _ hi).1]
      exact (A.left C (size _ hi)).mpr (h.active _ hi t ht)
    · rw [(hr _ hi).1]
      exact (A.right C _).mpr (hc.active _ hi t ht)
  · intro i hi
    rcases cases' i hi with hi|hi
    · rw [(hl _ hi).2];exact h.bottom _ hi
    · rw [(hr _ hi).2];exact hc.bottom _ hi
  · intro i hi
    rcases cases' i hi with hi|hi
    · rw [(hl _ hi).2];exact h.top _ hi
    · rw [(hr _ hi).2];exact hc.top _ hi
  · intro i hi j hj hn hm he
    rcases cases' i hi with hi|hi <;> rcases cases' j hj with hj|hj
    · rw [(hl _ hi).2,(hl _ hj).2]
      exact h.sep _ hi _ hj hn hm (((hl _ hi).1.symm.trans he).trans (hl _ hj).1)
    · rw [(hl _ hi).1,(hr _ hj).1] at he
      have := size _ hi;omega
    · rw [(hr _ hi).1,(hl _ hj).1] at he
      have := size _ hj;omega
    · rw [(hr _ hi).2,(hr _ hj).2]
      rw [(hr _ hi).1,(hr _ hj).1] at he
      exact hc.sep _ hi _ hj hn hm (Nat.add_left_cancel he)

theorem Place.singles (hh : ∀ i ∈ xs, X.height i ≤ u) :
    Place X X xs xs u id (fun _ => 0) :=
  ⟨fun _ hi => hi,fun _ _ _ h => h,fun _ _ => le_rfl,fun _ hi => by simpa using hh _ hi,
    fun _ _ _ _ he _ h => (he h).elim⟩

theorem singleton_cost {p : ℕ} {h : ℚ} (t : ℚ)
    (hh : ∀ i ∈ xs, Match p h k j (X.height i)) :
    costAt X (width p h k j) xs t ≤ inflation p * amount X xs t := by
  induction xs with
  | nil => simp [costAt,amount]
  | cons i xs ih =>
    have he := ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))
    have hi := (hh i List.mem_cons_self).2
    change costAt _ _ ([i]++xs) _ ≤ _
    rw [costAt,units_append,Nat.cast_add,mul_add]
    unfold costAt amount at he
    simp only [amount,List.map_cons,List.sum_cons,mul_add]
    apply add_le_add _ he
    by_cases ha : X.Active i t <;> simp [units,active,ha,hi]

end DSA.RAM.UnitHeap.Multi
