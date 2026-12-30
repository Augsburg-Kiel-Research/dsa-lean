/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMArrival

@[expose] public section

/-!
# Verifying the full arrival scan

The input order of this pass is the reverse of the stable descending
start sort used by the existing greedy coloring. Its output therefore
agrees with that coloring even at equal arrivals.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

def guard : Test 12 := ⟨.less,2,3⟩
def scan : Cmd := .loop guard arrive
def sorted (X : Instance ℕ) (xs : List ℕ) := xs.Pairwise fun i j => X.start j ≤ X.start i
def short (l r : ℕ → ℕ) (W : ℕ) (xs : List ℕ) := ∀ j ∈ xs, l j < W ∧ r j ≤ W

theorem scan_spec (h : Base I n a s) (hs : Saved X l W F ys s) (hx : Recover.Ranked X l r)
    (ha : I.size ≤ W) (hw : short l r W xs) (ht : Strips.Stream I a (Marks.pairs l r xs))
    (he : a + 2*xs.length = I.size) (ho : sorted X (xs.reverse ++ ys))
    (hd : (xs.reverse ++ ys).Nodup) (hc : F.card + xs.length + ys.length ≤ u) (hu : u ≤ W) :
    ∃ t, Exec I scan s t ((xs.length+1)*charge W u) ∧ Saved X l W F (xs.reverse ++ ys) t := by
  induction xs generalizing a ys s with
  | nil =>
    have hz : a = I.size := by simpa using he
    have hg : guard.eval s = false := by simp [guard,Test.eval,h.addr,h.span,hz,compareInt]
    refine ⟨s,(Exec.done hg).weaken ?_,hs⟩
    simp only [Test.cost,guard,h.addr,h.span,hz,List.length_nil,zero_add,one_mul,charge]
    have := narrow ha
    have := two W
    omega
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at hd ho ⊢
    rw [List.length_cons] at he hc
    obtain ⟨hi,hr⟩ := hw i List.mem_cons_self
    have hd' := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
    have hl : later X ys.toFinset i := by
      intro j hj
      exact (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 j (List.mem_toFinset.mp hj)
    obtain ⟨v,h₁,hv,hv',ht'⟩ := arrive_spec h hs hx ha hi hr ht hd' hl (by omega) hu
    obtain ⟨t,h₂,hh⟩ := ih hv hv' (fun j hj => hw j (List.mem_cons_of_mem _ hj)) ht'
      (by omega) ho hd (by rw [List.length_cons];omega)
    obtain ⟨hg,hb⟩ := counter_test (by omega : a ≤ I.size) h.addr h.span
    refine ⟨t,(Exec.more (hg.mpr (by omega)) h₁ h₂).weaken ?_,hh⟩
    rw [List.length_cons,Nat.succ_mul (xs.length+1)]
    have := narrow ha
    have := two W
    unfold charge
    omega

def main := setup ▷ scan
def program := main.program
def amount (W y x : ℕ) := initial W y + (x+1)*charge W (y+x)
def fuel (W y x : ℕ) := timeBound main (amount W y x)

theorem raw_spec (hx : Recover.Ranked X l r) (ho : sorted X xs) (hd : xs.Nodup)
    (ha : 2+ys.length+2*xs.length ≤ W) (hw : short l r W xs) (hy : ∀ i ∈ ys, i ≤ W) :
    ∃ t, Exec (tape l r W ys xs) main {} t (amount W ys.length xs.length) ∧
      t.out.reverse = (painted X ys.toFinset xs).reverse := by
  have he := tape_size l r W ys xs
  obtain ⟨s,h₁,h,ho',hm⟩ := setup_spec l r xs ha hy
  have hs : Saved X l W ys.toFinset [] s := by
    refine ⟨?_,ho'⟩
    rw [List.toFinset_nil]
    exact init_holds (by simpa using hm)
  obtain ⟨t,h₂,ht⟩ := scan_spec (u:=ys.length+xs.length) h hs hx (he.le.trans ha)
    (fun j hj => hw j (List.mem_reverse.mp hj)) (stream_new l r W ys xs)
    (by rw [List.length_reverse,he]) (by simpa using ho) (by simpa using hd)
    (by simp;exact List.toFinset_card_le _) (by omega)
  rw [List.length_reverse] at h₂
  rw [List.reverse_reverse,List.append_nil] at ht
  refine ⟨t,(h₁.seq h₂),?_⟩
  rw [ht.out]

theorem program_spec (hx : Recover.Ranked X l r) (ho : sorted X xs) (hd : xs.Nodup)
    (ha : 2+ys.length+2*xs.length ≤ W) (hw : short l r W xs) (hy : ∀ i ∈ ys, i ≤ W) :
    let t := runFor program (tape l r W ys xs) (fuel W ys.length xs.length)
    t.status = .halted ∧ result t = (painted X ys.toFinset xs).reverse ∧
      t.time ≤ fuel W ys.length xs.length := by
  obtain ⟨v,hv,he⟩ := raw_spec hx ho hd ha hw hy
  have hh := executes hv
  dsimp only at hh
  rw [he] at hh
  exact hh

end DSA.RAM.Rows
