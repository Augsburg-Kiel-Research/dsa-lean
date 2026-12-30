/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTake

@[expose] public section

/-!
# Alternating the two streams

The switch uses six fixed register moves. No copy of an unexamined
stream segment is charged or performed.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def exchange (r u : Reg) : Cmd :=
  .atom (.intMove 10 r) ▷ .atom (.intMove r u) ▷ .atom (.intMove u 10)

def exchanged (s : Store) (r u : Reg) : Store :=
  ((s.put 10 (s.reg r)).put r (s.reg u)).put u (s.reg r)

theorem exchange_spec (r u : Reg) (hr : r ≠ 10) (hu : u ≠ 10)
    (ha : bits (s.reg r) ≤ width W) (hb : bits (s.reg u) ≤ width W) :
    Exec I (exchange r u) s (exchanged s r u) (8*width W) := by
  let v := s.put 10 (s.reg r)
  let w := v.put r (s.reg u)
  have he := Exec.move I s 10 r
  have hf := Exec.move I v r u
  rw [show v.reg u = s.reg u from Function.update_of_ne hu _ _] at hf
  have hg := Exec.move I w u 10
  have hh : w.reg 10 = s.reg r := by
    rw [show w.reg 10 = v.reg 10 from Function.update_of_ne hr.symm _ _]
    simp [v,Frame.put]
  rw [hh] at hg
  have := two W
  exact (he.seq (hf.seq hg)).weaken (by omega)

def switch : Cmd :=
  exchange 3 4 ▷ exchange 5 6 ▷ .atom (.intBinary .add 7 7 1)

theorem switch_spec (h : Core I W k n d p xs ys s) (hd : d < n) :
    ∃ t, Exec I switch s t (24*width W) ∧ Core I W k n (d+1) p ys xs t ∧ t.out = s.out := by
  let u := exchanged s 3 4
  let v := exchanged u 5 6
  have he := exchange_spec (I:=I) 3 4 (by decide) (by decide) h.first.cost.2 h.other.cost.2
  have ha : bits (u.reg 5) ≤ width W := by
    simpa [u,exchanged,Frame.put,Function.update] using h.first.cost.1
  have hb : bits (u.reg 6) ≤ width W := by
    simpa [u,exchanged,Frame.put,Function.update] using h.other.cost.1
  have hf := exchange_spec (I:=I) 5 6 (by decide) (by decide) ha hb
  have hg := Exec.binary I v .add 7 7 1 (by simp)
  have hc : v.reg 7 = d := by simpa [v,u,exchanged,Frame.put,Function.update] using h.phase
  have h₁ : v.reg 1 = 1 := by simpa [v,u,exchanged,Frame.put,Function.update] using h.one
  rw [hc,h₁,show evaluateInt .add d 1 = (d+1:ℕ) by simp [evaluateInt]] at hg
  refine ⟨_,(he.seq (hf.seq hg)).weaken ?_,?_,rfl⟩
  · have := inc_price ((Nat.succ_le_of_lt hd).trans h.short)
    have := two W
    omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,h.table,h.small,h.short,hd⟩ <;>
      simp [v,u,exchanged,Frame.put,Function.update,h.zero,h.one,h.chunk,h.other,h.first,h.limit]

def strip : Cmd := .atom (.intMove 9 2) ▷ take ▷ switch

theorem strip_spec (h : Core I W k n d p xs ys s) (hd : d < n) :
    let v := fetch p k xs
    ∃ t, Exec I strip s t (tick W * (v.checks+2)) ∧
      Core I W k n (d+1) (disable v.chosen p) ys v.tail t ∧
      t.out = (words (label d v.chosen)).reverse ++ s.out := by
  have he := Exec.move I s 9 2
  rw [h.chunk] at he
  obtain ⟨u,hf,hu,ho⟩ := take_spec (h.put 9 k (by decide)) (by simp [Frame.put]) h.small
  obtain ⟨t,hg,ht,ho'⟩ := switch_spec hu hd
  refine ⟨t,(he.seq (hf.seq hg)).weaken ?_,ht,ho'.trans ho⟩
  have := narrow h.small
  have := two W
  rw [show (fetch p k xs).checks+2 = (fetch p k xs).checks+1+1 from rfl,
    Nat.mul_succ _ ((fetch p k xs).checks+1)]
  unfold tick
  omega

end DSA.RAM.Strips
