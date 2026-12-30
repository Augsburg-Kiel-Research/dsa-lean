/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSwitch

@[expose] public section

/-!
# Total cost of all strip selections

Each round advances a cursor by its number of examined labels.
Charging the sum of the two remaining lengths at entry pays for
all reads, including ones whose label has already been disabled.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def guard : Test 12 := ⟨.less,7,8⟩
def select : Cmd := .loop guard strip

theorem Core.test (h : Core I W k n d p xs ys s) :
    (guard.eval s = true ↔ d < n) ∧ guard.cost s ≤ 3*width W := by
  have hh := counter_test h.stage h.phase h.limit
  have := narrow h.short
  have := two W
  exact ⟨hh.1,hh.2.trans (by omega)⟩

def bill (W r a b : ℕ) := tick W * (r*3+a+b+1)

theorem bill_split {r : ℕ} (p : ℕ → Bool) (k W : ℕ) (xs ys : List ℕ) :
    let v := fetch p k xs
    tick W * (v.checks+2) + bill W r ys.length v.tail.length + tick W =
      bill W (r+1) xs.length ys.length := by
  obtain ⟨_,_,h,_⟩ := fetch_spec p k xs
  dsimp only [bill]
  rw [← mul_add,← Nat.mul_succ]
  congr 1
  omega

theorem select_spec {r : ℕ} (h : Core I W k n d p xs ys s) (hr : d+r = n) :
    ∃ t, Exec I select s t (bill W r xs.length ys.length) ∧
      t.out = (words (trace k r d p xs ys)).reverse ++ s.out := by
  induction r generalizing s p d xs ys with
  | zero =>
    have he : guard.eval s = false := Bool.eq_false_iff.mpr (mt h.test.1.mp (by omega))
    refine ⟨s,(Exec.done he).weaken ?_,rfl⟩
    have hc := h.test.2
    have hb : tick W ≤ bill W 0 xs.length ys.length :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    apply le_trans _ hb
    unfold tick
    omega
  | succ r ih =>
    have hd : d < n := by omega
    obtain ⟨u,he,hu,ho⟩ := strip_spec h hd
    obtain ⟨t,hf,ht⟩ := ih hu (by omega)
    refine ⟨t,(Exec.more (h.test.1.mpr hd) he hf).weaken ?_,?_⟩
    · have h₀ : guard.cost s + 1 ≤ tick W := by
        have := h.test.2
        have := two W
        unfold tick
        omega
      rw [← bill_split p k W xs ys]
      omega
    · rw [trace,words_append,List.reverse_append,List.append_assoc,ht,ho]

def tape (k : ℕ) (xs ys : List ℕ) : Input :=
  ((k:ℤ)::(xs.length:ℤ)::(xs.map Int.ofNat ++ ys.map Int.ofNat)).toArray

theorem stream_aux (front back : List ℤ) (xs : List ℕ) :
    Stream ((front ++ xs.map Int.ofNat ++ back).toArray) front.length xs := by
  induction xs generalizing front with
  | nil => trivial
  | cons i xs ih =>
    rw [Stream]
    refine ⟨⟨by simp,?_⟩,?_⟩
    · simp [List.append_assoc]
    · have hh := ih (front ++ [(i:ℤ)])
      simpa [List.append_assoc] using hh

structure Packed (I : Input) (k n : ℕ) (xs ys : List ℕ) : Prop where
  size : I.size = 2+n+n
  first : ∀ h : 0 < I.size, I[0] = (k:ℤ)
  second : ∀ h : 1 < I.size, I[1] = (n:ℤ)
  left : Stream I 2 xs
  right : Stream I (2+n) ys
  length : xs.length = n
  equal : ys.length = n

theorem packed (k : ℕ) (h : ys.length = xs.length) :
    Packed (tape k xs ys) k xs.length xs ys := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl,?_,?_,rfl,h⟩
  · simp [tape,h];omega
  · simpa [tape,List.append_assoc] using stream_aux [(k:ℤ),xs.length] (ys.map Int.ofNat) xs
  · simpa [tape,List.append_assoc,add_comm,add_left_comm,add_assoc] using
      stream_aux ([(k:ℤ),xs.length] ++ xs.map Int.ofNat) [] ys

end DSA.RAM.Strips
