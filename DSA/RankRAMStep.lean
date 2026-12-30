/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMUpdate

@[expose] public section

/-!
# Real and padded steps of the rank scan

Every accepted label produces two consecutive output words. Only
the scan cursor changes on the padded branch besides the input register.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

def advance (r : Reg) : Cmd := .atom (.intBinary .add r r 1)

theorem advance_spec (r : Reg) (h : s.reg r = i) (h₁ : s.reg 1 = 1) (hi : i < N) :
    Exec I (advance r) s (s.put r (i+1:ℕ)) (4*(cap N+1)) := by
  have he := Exec.binary I s .add r r 1 (by simp)
  have he₁ : s.reg 1 = (1:ℕ) := h₁
  rw [h,he₁,add_price,show evaluateInt .add i (1:ℕ) = (i+1:ℕ) by simp [evaluateInt]] at he
  have ha := short (n := N) (i := i) (by omega)
  have hb := short (n := N) (i := i+1) (by omega)
  have hc := short (n := N) (i := 1) (by omega)
  exact he.weaken (by omega)

def publish : Cmd :=
  .atom (.emit 10) ▷ .atom (.emit 7) ▷ .atom (.intMove 9 10) ▷ advance 6 ▷ advance 5

theorem publish_spec (hn : n ≤ N) (hi : i < N) (hj : x i < n)
    (h : Core x N n i (labels x n i).length s) (ht : s.reg 10 = x i)
    (hr : s.reg 7 = rank v n (x i)) (ho : s.out = (words v n (labels x n i)).reverse) :
    ∃ t, Exec I publish s t (24*(cap N+1)) ∧ Ready v x N n (i+1) t := by
  let j := x i
  let r := rank v n (x i)
  let a := (labels x n i).length
  let u := ((s.send j).send r).put 9 j
  let w := u.put 6 (a+1:ℕ)
  have ha : a < N := lt_of_le_of_lt (labels_length _ _ _) hi
  have he := Exec.emit I s 10
  have hf := Exec.emit I (s.send j) 7
  have hg := Exec.move I ((s.send j).send r) 9 10
  rw [ht] at he
  rw [show (s.send j).reg 7 = r from hr] at hf
  rw [show ((s.send j).send r).reg 10 = j from ht] at hg
  have hb : u.reg 6 = a := by simpa [u,Frame.put,Frame.send,Function.update,a] using h.accepted
  have hc : u.reg 1 = 1 := by simpa [u,Frame.put,Frame.send,Function.update] using h.one
  have hd : w.reg 5 = i := by simpa [w,u,Frame.put,Frame.send,Function.update] using h.index
  have hl : w.reg 1 = 1 := by simpa [w,Frame.put,Function.update] using hc
  have hp := advance_spec (I:=I) _ hb hc ha
  have hq := advance_spec (I:=I) _ hd hl hi
  refine ⟨_,(he.seq (hf.seq (hg.seq (hp.seq hq)))).weaken ?_,?_⟩
  · have hj' := short (n := N) (i := x i) (by omega)
    have hr' := short (n := N) (i := rank v n (x i)) (by have := rank_bound v n (x i); omega)
    unfold j r
    omega
  · have he' := (labels_succ x n i).trans (ite_eq_left hj)
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,h.memory⟩,?_,?_,?_⟩ <;>
      simp [w,u,Frame.put,Frame.send,Function.update,h.zero,h.one,h.two,h.count,h.real,
        he',j,r,a,prev_append,old,hr,ho,words,List.reverse_append]

def valid : Test 20 := ⟨.less,10,4⟩
def body : Cmd :=
  .atom (.loadInt 10 5) ▷ .cond valid (update ▷ publish) (advance 5)

theorem body_spec (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N) (hi : i < N)
    (h : Ready v x N n i s) (hl : traffic v x n i ≤ L) :
    ∃ t, Exec I body s t (stepCost N L (traffic v x n i)) ∧ Ready v x N n (i+1) t := by
  let u := s.put 10 (x i)
  have he := Exec.load I s 10 5 i h.index
  rw [h.memory _ hi] at he
  have hu : Ready v x N n i u := h.read (x i)
  have ht : u.reg 10 = x i := by simp [u,Frame.put]
  have hv : valid.eval u = decide (x i < n) := by
    simp [Test.eval,compareInt,valid,ht,hu.real]
  have hb := short (n:=N) (i:=i) (by omega)
  have hc := short (n:=N) (i:=n) (by omega)
  have hd := short (n:=N) (i:=x i) (by have := hs.valid hi;omega)
  have hw : valid.cost u ≤ 2*cap N+1 := by
    simp only [Test.cost,valid,ht,hu.real]
    omega
  unfold u at hw
  by_cases hj : x i < n
  · obtain ⟨t,h₁,hut,hr,ht'⟩ := update_spec hp hs hn hi hj hu ht hl
    obtain ⟨z,h₂,hz⟩ := publish_spec (I:=I) hn hi hj (hu.toCore.same hut) ht' hr
      (hut.out.trans hu.sent)
    refine ⟨z,(he.seq (Exec.yes (hv.trans (decide_eq_true hj)) (h₁.seq h₂))).weaken ?_,hz⟩
    unfold stepCost
    omega
  · have h₁ := advance_spec (I:=I) _ hu.index hu.one hi
    refine ⟨_,(he.seq (Exec.no (hv.trans (decide_eq_false hj)) h₁)).weaken ?_,?_⟩
    · unfold stepCost
      omega
    · have he' := (labels_succ x n i).trans (ite_eq_right hj)
      refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,hu.memory⟩,?_,?_,?_⟩ <;>
        simp [Frame.put,Function.update,hu.zero,hu.one,hu.two,hu.count,hu.real,
          he',hu.last,hu.value,hu.accepted,hu.sent]

end DSA.RAM.Sorting.Ranks
