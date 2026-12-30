/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMInit

@[expose] public section

/-!
# A compiled two-cursor selection program

The header holds the strip width and the stream length. It is
followed by the two sorted streams of integer labels. The output
contains each label once, along with its strip index. For keys,
labels and lengths bounded by W the charged time is linear in
the number of records times the bit length of W.
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def main := init ▷ select
def program := main.program
def fuel (n W : ℕ) := timeBound main (tick W * (5*n+2))

theorem raw_spec (hp : Packed I k n xs ys) (h : Valid W k n xs ys) :
    ∃ t, Exec I main {} t (tick W * (5*n+2)) ∧
      t.out.reverse = words (trace k n 0 liveAll xs ys) := by
  obtain ⟨s,he,hs,ho⟩ := init_spec hp h
  obtain ⟨t,hf,ht⟩ := select_spec hs (zero_add n)
  have he' : Exec I main {} t (tick W * (5*n+2)) := by
    refine (he.seq hf).weaken ?_
    rw [bill,hp.length,hp.equal,← mul_one (tick W),mul_assoc,one_mul]
    ring_nf
    exact le_rfl
  refine ⟨t,he',?_⟩
  rw [ht,ho,List.append_nil,List.reverse_reverse]

theorem program_spec (hp : Packed I k n xs ys) (h : Valid W k n xs ys) :
    let u := runFor program I (fuel n W)
    u.status = .halted ∧ result u = words (trace k n 0 liveAll xs ys) ∧ u.time ≤ fuel n W := by
  obtain ⟨v,hv,he⟩ := raw_spec hp h
  have hh := executes hv
  dsimp only at hh
  rw [he] at hh
  exact hh

def rest (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) :=
  let m := b*s*s
  let ys := (Box.byStart X).sort xs
  ((Box.byStop X).sort (ys.drop m)).drop m

def stream (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) :=
  let ys := rest X b s xs
  tape (b*s) ((Box.byStart X).sort ys) ys

theorem lengths (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) :
    (rest X b s xs).length ≤ xs.length := by
  unfold rest
  dsimp only
  rw [List.length_drop,((Box.byStop X).perm _).length_eq,List.length_drop,
    ((Box.byStart X).perm _).length_eq]
  omega

theorem strips_spec (X : Instance ℕ) {s : ℕ} (hb : 0 < b) (hs : 0 < s) (hd : xs.Nodup)
    (hW : 2+xs.length+xs.length ≤ W) (hk : b*s ≤ W) (hx : ∀ i ∈ xs, i ≤ W) :
    let ys := rest X b s xs
    let u := runFor program (stream X b s xs) (fuel ys.length W)
    u.status = .halted ∧ u.time ≤ fuel ys.length W ∧
      ∃ ps, result u = words ps ∧ (ps.map Prod.fst).Perm ys ∧
        (∀ e ∈ ps, e.2 < ys.length) ∧
        batches b s ys.length 0 (startOrder X) (endOrder X) ps = (Box.cohort X b s xs).ordinary := by
  let ys := rest X b s xs
  let zs := (Box.byStart X).sort ys
  have hh : zs.Perm ys := (Box.byStart X).perm _
  have hp : Packed (stream X b s xs) (b*s) ys.length zs ys := by
    have := packed (b*s) hh.length_eq.symm
    rw [hh.length_eq] at this
    exact this
  have hy : Paired (startOrder X) (endOrder X) liveAll zs ys := prepared _ _ hd (b*s*s)
  have he (l : List ℕ) : l.filter liveAll = l := List.filter_eq_self.mpr fun _ _ => rfl
  have hz : zs.Nodup := by simpa only [he] using hy.nodup
  have hl : ys.length ≤ xs.length := lengths _ _ _ _
  have hm (i : ℕ) (hi : i ∈ ys) : i ≤ W := by
    apply hx
    apply ((Box.byStart X).perm xs).mem_iff.mp
    apply (List.drop_sublist (b*s*s) _).subset
    apply ((Box.byStop X).perm _).mem_iff.mp
    exact (List.drop_sublist (b*s*s) _).subset hi
  obtain ⟨hu,ho,ht⟩ := program_spec hp
    (show Valid W (b*s) ys.length zs ys from
      ⟨by omega,hk,hz,hh.nodup_iff.mp hz,fun i hi => hm i (hh.mem_iff.mp hi),hm⟩)
  have ht' := trace_perm (k:=b*s) (n:=ys.length) hy
    (by rw [he];exact Box.strips_fuel hb hs _) 0
  rw [he] at ht'
  refine ⟨hu,ht,_,ho,ht',?_,?_⟩
  · intro e he'
    simpa using (trace_range _ _ _ _ _ _ _ he').2
  · rw [decode]
    exact (alternating_spec X b s hd).1

end DSA.RAM.Strips
