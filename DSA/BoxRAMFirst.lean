/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTest

@[expose] public section

/-!
# Scan of the marks for one job
-/
namespace DSA.RAM.Dispatch
open Block Box
open Box.Fast (Stable)
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {ms ls rs : List ℚ} {m : ℚ}

def winner (X : Instance ℕ) (i u k : ℕ) (ms : List ℚ) :=
  if k = 0 then pick X i u ms else k

theorem winner_cons (X : Instance ℕ) (i k : ℕ) (hu : 0 < u) (m : ℚ) (ms : List ℚ) :
    winner X i (u+1) (offer X i u k m) ms = winner X i u k (m::ms) := by
  by_cases hk : k = 0
  · by_cases hh : X.Active i m <;> simp [winner,offer,pick,hk,active,hh,hu.ne']
  · simp [winner,offer,hk]

theorem count_cons (X : Instance ℕ) (i j : ℕ) (m : ℚ) (ms : List ℚ) :
    shift X i j m + count X i ms = j + count X i (m::ms) := by
  by_cases hh : m ≤ X.start i <;> simp [shift,count,key,hh]
  omega

theorem count_le (X : Instance ℕ) (i : ℕ) (ms : List ℚ) :
    count X i ms ≤ ms.length := List.length_filter_le _ _

theorem pick_le (X : Instance ℕ) (i u : ℕ) (ms : List ℚ) :
    pick X i u ms ≤ u + ms.length := by
  induction ms generalizing u with
  | nil => simp [pick]
  | cons m ms ih =>
    rw [pick,List.length_cons]
    split <;> have := ih (u+1) <;> omega

def each : Cmd := read ▷ increase ▷ choose ▷ advance
def more : Test 12 := ⟨.less,7,4⟩
def inner : Cmd := .loop more each

theorem inner_spec (hx : Recover.Ranked X l r) (hs : Ready I l r n a i u j k s)
    (ha : I.size ≤ W) (hn : n ≤ I.size) (hd : u+ms.length = n)
    (hi : l i ≤ W ∧ r i ≤ W) (hm : Ranked W ms)
    (hu : 0 < u) (hj : j ≤ u) (hk : k ≤ u) (ht : Strips.Stream I u (ms.map mark)) :
    ∃ t, Exec I inner s t ((ms.length+1)*(40*width W)) ∧
      Ready I l r n a i n (j+count X i ms) (winner X i u k ms) t ∧ t.out = s.out := by
  induction ms generalizing s u j k with
  | nil =>
    have hz : u = n := by simpa using hd
    subst u
    have h₀ : more.eval s = false := by simp [more,Test.eval,hs.pos,hs.size,compareInt]
    have hf : winner X i n k [] = k := by by_cases h : k = 0 <;> simp [winner,h,pick]
    rw [hf]
    refine ⟨s,(Exec.done h₀).weaken ?_,hs,rfl⟩
    simp only [Test.cost,more,hs.pos,hs.size,List.length_nil,zero_add,one_mul]
    have := narrow (hn.trans ha)
    have := two W
    omega
  | cons m ms ih =>
    obtain ⟨⟨hw,he⟩,ht⟩ := ht
    rw [List.length_cons] at hd
    obtain ⟨hg,hc⟩ := counter_test (by omega : u ≤ n) hs.pos hs.size
    have hmark := hm m List.mem_cons_self
    obtain ⟨v,h₁,hv,hv',ho⟩ := read_spec hs ha hw he hmark.2
    obtain ⟨w,h₂,hv₂,hv₂',ho'⟩ := increase_spec hx hv hv' hmark hi.1 (by omega)
    obtain ⟨q,h₃,hq,ho''⟩ := choose_spec hx hv₂ hv₂' hmark hi (by omega) (by omega)
    obtain ⟨p,h₄,hp,ho₄⟩ := advance_spec (W:=W) hq (by omega)
    obtain ⟨t,h₅,hh,ho₅⟩ := ih hp (by omega)
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by omega)
      (by unfold shift;split <;> omega) (by unfold offer;split <;> omega) ht
    rw [winner_cons _ _ _ hu,count_cons] at hh
    refine ⟨t,(Exec.more (hg.mpr (by omega)) (h₁.seq (h₂.seq (h₃.seq h₄))) h₅).weaken ?_,
      hh,ho₅.trans (ho₄.trans (ho''.trans (ho'.trans ho)))⟩
    rw [List.length_cons,Nat.succ_mul (ms.length+1)]
    have := narrow (hn.trans ha)
    have := two W
    omega

end DSA.RAM.Dispatch
