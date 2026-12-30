/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMTraffic

@[expose] public section

/-!
# Updating the first position of a tie class

Registers 3 and 4 hold the padded and unpadded counts. Registers 5
and 6 count scanned and accepted records. Register 7 holds the previous
rank. Registers 9 and 10 hold the preceding and current real labels.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

def words (v : Key) (n : ℕ) (xs : List ℕ) :=
  xs.flatMap fun (i : ℕ) => [(i:ℤ),(rank v n i:ℤ)]

structure Core (x : Table) (N n i a : ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  two : s.reg 2 = 2
  count : s.reg 3 = N
  real : s.reg 4 = n
  index : s.reg 5 = i
  accepted : s.reg 6 = a
  memory : Holds s x N

structure Ready (v : Key) (x : Table) (N n i : ℕ) (s : Store) : Prop
    extends Core x N n i (labels x n i).length s where
  last : s.reg 9 = prev (labels x n i)
  value : s.reg 7 = old v n (labels x n i)
  sent : s.out = (words v n (labels x n i)).reverse

theorem Core.same {a : ℕ} (h : Core x N n i a s) (hs : Same 7 s t) : Core x N n i a t :=
  ⟨(hs.reg 0 (by decide)).trans h.zero,(hs.reg 1 (by decide)).trans h.one,
    (hs.reg 2 (by decide)).trans h.two,(hs.reg 3 (by decide)).trans h.count,
    (hs.reg 4 (by decide)).trans h.real,(hs.reg 5 (by decide)).trans h.index,
    (hs.reg 6 (by decide)).trans h.accepted,fun _ hi => by rw [hs.mem,h.memory _ hi]⟩

theorem Ready.check (h : Ready v x N n i s) (hi : i ≤ N) :
    let guard : Test 20 := ⟨.less,5,3⟩
    (guard.eval s = true ↔ i < N) ∧ guard.cost s ≤ 2*cap N+1 := by
  have hc := counter_test hi h.index h.count
  have hb := short (n := N) (i := N) (by omega)
  exact ⟨hc.1,hc.2.trans (by omega)⟩

theorem Ready.read (h : Ready v x N n i s) (j : ℕ) :
    Ready v x N n i (s.put 10 j) := by
  have hs : Same 10 s (s.put 10 j) := (Same.refl _ s).put _ _ (by decide)
  exact ⟨h.toCore.same (hs.mono (by decide)),(hs.reg 9 (by decide)).trans h.last,
    (hs.reg 7 (by decide)).trans h.value,h.sent⟩

def fresh : Test 20 := ⟨.equal,6,0⟩
def greater : Test 20 := ⟨.less,15,16⟩

def update : Cmd :=
  .cond fresh .skip (products ▷ .cond greater (.atom (.intMove 7 6)) .skip)

theorem update_spec (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (hi : i < N) (hj : x i < n) (h : Ready v x N n i s) (ht : s.reg 10 = x i)
    (hl : traffic v x n i ≤ L) :
    let c := traffic v x n i
    ∃ t, Exec I update s t (bill N L c + 6*(cap N+1)+2*c) ∧ Same 7 s t ∧
      t.reg 7 = rank v n (x i) ∧ t.reg 10 = x i := by
  dsimp only
  let xs := labels x n i
  have ha : bits xs.length ≤ cap N :=
    short ((labels_length x n i).trans (by omega))
  have h₀ : fresh.cost s = bits xs.length + 1 + 1 := by
    simp only [Test.cost,fresh,h.accepted,h.zero];rfl
  have hf : fresh.eval s = true ↔ xs = [] := by
    simp [fresh,Test.eval,compareInt,h.accepted,h.zero,xs]
  have hr := hs.next hn hi hj
  by_cases he : xs = []
  · refine ⟨s,(Exec.yes (hf.mpr he) (Exec.skip _)).weaken ?_,Same.refl _ _,?_,ht⟩
    · rw [h₀];omega
    · rw [hr,ite_eq_left he,h.value,old,ite_eq_left he]
  · have hf' : fresh.eval s = false := Bool.eq_false_iff.mpr (mt hf.mp he)
    have hc : traffic v x n i = weight v (prev xs) + weight v (x i) := by
      rw [traffic,ite_eq_left hj,charge,ite_eq_right he]
    rw [hc] at hl ⊢
    obtain ⟨t,hm,hst,h₁,h₂⟩ := multiply hp ((prev_lt he).trans_le hn)
      (hj.trans_le hn) h.last ht h.one hl
    have hg : greater.eval t = decide (v (prev xs) < v (x i)) := by
      simp [Test.eval,greater,compareInt,h₁,h₂,crossProd,cross,xs]
    have hb : greater.cost t ≤ weight v (prev xs) + weight v (x i) + 1 := by
      have hL : bits (crossProd (v (prev xs)) (v (x i))) ≤
          bits (v (prev xs)).num + bits (v (x i)).den := product _ _
      have hR : bits (crossProd (v (x i)) (v (prev xs))) ≤
          bits (v (x i)).num + bits (v (prev xs)).den := product _ _
      rw [Test.cost]
      simp only [greater,h₁,h₂,weight]
      unfold xs at *
      omega
    have ht' := (hst.reg 10 (by decide)).trans ht
    rw [hr,ite_eq_right he]
    by_cases hlt : v (prev xs) < v (x i)
    · have h₃ := Exec.move I t 7 6
      have hh : t.reg 6 = xs.length := (hst.reg 6 (by decide)).trans h.accepted
      rw [hh] at h₃
      have hg' := hg.trans (decide_eq_true hlt)
      refine ⟨_,(Exec.no hf' (hm.seq (Exec.yes hg' h₃))).weaken ?_,
        (hst.mono (by decide)).put 7 _ (by decide),?_,?_⟩
      · rw [h₀]
        unfold xs at *
        omega
      · rw [ite_eq_left hlt];simp [Frame.put,xs]
      · simpa [Frame.put,Function.update] using ht'
    · have hg' := hg.trans (decide_eq_false hlt)
      refine ⟨t,(Exec.no hf' (hm.seq (Exec.no hg' (Exec.skip _)))).weaken ?_,
        hst.mono (by decide),?_,ht'⟩
      · rw [h₀]
        unfold xs at *
        omega
      · rw [ite_eq_right hlt,hst.reg 7 (by decide),h.value]

end DSA.RAM.Sorting.Ranks
