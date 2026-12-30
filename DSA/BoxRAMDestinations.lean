/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPriority

@[expose] public section

/-!
# Indexing jobs by cohort or gap

A positive code names the one-based position of the first matching
mark in priority order. Code zero sends the job to its gap. The
second output word is its gap number, independent of mark order.
-/
namespace DSA.RAM.Dispatch
open Block Box
open Box.Fast (Stable)
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {ms ls rs : List ℚ} {m : ℚ}

def pick (X : Instance ℕ) (i : ℕ) : ℕ → List ℚ → ℕ
  | _, [] => 0
  | a, m::ms => if active X m i then a else pick X i (a+1) ms

theorem pick_low (X : Instance ℕ) (i a : ℕ) (ms : List ℚ) :
    pick X i a ms = 0 ∨ a ≤ pick X i a ms := by
  induction ms generalizing a with
  | nil => exact Or.inl rfl
  | cons m ms ih =>
    rw [pick]
    split <;> first | exact Or.inr le_rfl | have := ih (a+1);omega

theorem pick_zero (X : Instance ℕ) (i : ℕ) (ha : 0 < a) (ms : List ℚ) :
    pick X i a ms = 0 ↔ hits X ms i = false := by
  induction ms generalizing a with
  | nil => simp [pick,hits]
  | cons m ms ih =>
    have hh := ih (a:=a+1) (by omega)
    unfold hits at *
    by_cases ht : active X m i = true <;> simp [pick,ht,hh,ha.ne']

def assigned (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) (p : ℕ → ℕ) : ℕ → List ℚ → Cohort ℕ
  | _, [] => zero
  | a, _::ms =>
    (cohort X b s (xs.filter fun i => decide (p i = a))).join
      (assigned X b s xs p (a+1) ms)

theorem assigned_congr (X : Instance ℕ) (b s : ℕ) (ms : List ℚ) {p q : ℕ → ℕ}
    (h : ∀ j, a ≤ j → (xs.filter fun i => decide (p i = j)) =
      (ys.filter fun i => decide (q i = j))) :
    assigned X b s xs p a ms = assigned X b s ys q a ms := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih =>
    rw [assigned,assigned,h _ le_rfl,ih (fun j hj => h j (by omega))]

theorem assigned_eq (X : Instance ℕ) (b s : ℕ) (ha : 0 < a) (ms : List ℚ) (xs : List ℕ) :
    assigned X b s xs (fun i => pick X i a ms) a ms = route X b s ms xs := by
  induction ms generalizing a xs with
  | nil => rfl
  | cons m ms ih =>
    rw [assigned,route,← ih (a:=a+1) (by omega)]
    congr 1
    · congr 1
      apply List.filter_congr
      intro i _
      have h := pick_low X i (a+1) ms
      have hh : pick X i (a+1) ms ≠ a := by omega
      by_cases ht : active X m i = true <;> simp [pick,ht,hh]
    · apply assigned_congr
      intro j hj
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      have h : a ≠ j := by omega
      by_cases ht : active X m i = true <;> simp [pick,ht,h]

theorem assigned_priority (X : Instance ℕ) (b s : ℕ) (ho : ms.Pairwise (· ≤ ·))
    (h : ms.length < 2^n) (xs : List ℕ) :
    assigned X b s xs (fun i => pick X i 1 (priority n ms)) 1 (priority n ms) =
      balanced X b s n ms (xs.filter (hits X ms)) := by
  rw [assigned_eq _ _ _ Nat.zero_lt_one,← route_eq X b s ho h]
  symm
  apply route_restrict
  intro m hm i _ hi
  exact hits_iff.mpr ⟨m,(priority_perm h).mem_iff.mp hm,of_decide_eq_true hi⟩

theorem rest_priority (X : Instance ℕ) (h : ms.length < 2^n) (xs : List ℕ) :
    (xs.filter fun i => decide (pick X i 1 (priority n ms) = 0)) =
      xs.filter (fun i => !hits X ms i) := by
  apply List.filter_congr
  intro i _
  have he : hits X (priority n ms) i = hits X ms i := by
    rw [Bool.eq_iff_iff]
    simp [hits_iff,(priority_perm h).mem_iff]
  rw [Bool.eq_iff_iff]
  simp [pick_zero X i Nat.zero_lt_one,he]

def count (X : Instance ℕ) (i : ℕ) (ms : List ℚ) := (key ms (X.start i)).length

theorem count_priority (X : Instance ℕ) (i : ℕ) (h : ms.length < 2^n) :
    count X i (priority n ms) = (key ms (X.start i)).length :=
  ((priority_perm h).filter _).length_eq

def mark (m : ℚ) := m.num.natAbs

def Ranked (W : ℕ) (ms : List ℚ) := ∀ m ∈ ms, (mark m:ℚ) = m ∧ mark m ≤ W

theorem ranked_markers (h : Recover.Ranked X l r)
    (hx : Marks.short l r W xs) (hy : Marks.short l r W ys) :
    Ranked W (Algorithm.markers X ys.toFinset xs (Fast.median X xs)) := by
  rw [Marks.marks_eq h]
  intro m hm
  simp only [Finset.mem_sort,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    List.mem_toFinset,Marks.selected,List.mem_filter] at hm
  rcases hm with rfl | ⟨i,⟨hi,_⟩,rfl⟩ | ⟨i,⟨hi,_⟩,rfl⟩
  · have hb : Marks.starts l xs ≤ W := by
      unfold Marks.starts
      split
      · exact (hx _ (List.getElem_mem _)).1
      · exact Nat.zero_le _
    simp [mark,hb]
  · simp [mark,(hy i hi).1]
  · simp [mark,(hy i hi).2]

theorem ranked_priority (h : Ranked W ms) (hfit : ms.length < 2^n) :
    Ranked W (priority n ms) :=
  fun m hm => h m ((priority_perm hfit).mem_iff.mp hm)

end DSA.RAM.Dispatch
