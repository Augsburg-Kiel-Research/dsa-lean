/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMEmit

@[expose] public section

/-!
# Compiled recovery program on ranked endpoints

A single sweep processes all auxiliary bands. Its input length
counts each residual label once, even if the band has many holes.
The output triples reconstruct the members, component identifiers
and internal offsets of the unit grouping.
-/
namespace DSA.RAM.Recover
open Block
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}
variable {a h : ℕ} {z : Job} {js : List Job} {I : Input}
variable {s t : Store}
open Strips (width narrow two)

def main := start ▷ scan
def program := main.program
def fuel (n W : ℕ) := timeBound main (16*width W + (n+1)*clock W)

theorem raw_spec (hp : 0 < b) (hb : b ≤ W) (hi : 1+5*js.length ≤ W)
    (hw : ∀ z ∈ js, Small l r c W z) :
    ∃ t, Exec (tape l r c b js) main {} t (16*width W + (js.length+1)*clock W) ∧
      t.out.reverse = output l r c b 0 0 js := by
  let I := tape l r c b js
  have he : I.size = 1+5*js.length := tape_size _ _ _ _ _
  have ha := he.le.trans hi
  obtain ⟨s,h₁,hs,ho⟩ := start_spec (I:=I) (b:=b) (by omega) rfl ha hb
  have ht : Strips.Stream I 1 (payload l r c js) := by
    simpa [I,tape] using Strips.stream_aux [(b:ℤ)] [] (payload l r c js)
  obtain ⟨t,h₂,ht'⟩ := scan_spec hb hp ha (by decide) (Nat.zero_le _) hs he.symm ht hw
  refine ⟨t,(h₁.seq h₂),?_⟩
  rw [ht',ho,List.append_nil,List.reverse_reverse]

theorem program_spec (hp : 0 < b) (hb : b ≤ W) (hi : 1+5*js.length ≤ W)
    (hw : ∀ z ∈ js, Small l r c W z) :
    let u := runFor program (tape l r c b js) (fuel js.length W)
    u.status = .halted ∧ result u = output l r c b 0 0 js ∧ u.time ≤ fuel js.length W := by
  obtain ⟨v,hv,he⟩ := raw_spec hp hb hi hw
  have hh := executes hv
  dsimp only at hh
  rw [he] at hh
  exact hh

def input (X : Instance ℕ) (l r c : ℕ → ℕ) (b n : ℕ) (xs : List ℕ) :=
  tape l r c b (jobs X b c n xs)

theorem bands_spec (h : Ranked X l r) (hp : 0 < b) (hb : b ≤ W)
    (hi : 1+5*xs.length ≤ W) (hn : ∀ i ∈ xs, c i < n)
    (hw : ∀ i ∈ xs, i ≤ W ∧ l i ≤ W ∧ r i ≤ W ∧ c i ≤ W) :
    let I := input X l r c b n xs
    let u := runFor program I (fuel xs.length W)
    I.size = 1+5*xs.length ∧ u.status = .halted ∧
      result u = code c b 1 (Box.Fast.auxiliary X b c n xs) ∧ u.time ≤ fuel xs.length W := by
  have hh := jobs_perm (b:=b) X hn
  have he : (jobs X b c n xs).length = xs.length := by simpa using hh.length_eq
  have hs : ∀ z ∈ jobs X b c n xs, Small l r c W z := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hw _ (hh.mem_iff.mp (List.mem_map.mpr ⟨_,hz,rfl⟩))
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hu := program_spec hp hb (by rw [he];exact hi) hs
  rw [he,jobs_eq h] at hu
  exact ⟨by rw [input,tape_size,he],hu⟩

open Box.Fast (plan rowCount)

def room (b s n t : ℕ) := 1+5*n+b+rowCount b s n+t

theorem residual_spec {s m : ℕ} (h : Ranked X l r) (hp : 0 < b) (hs : 0 < s)
    (hd : xs.Nodup) (hw : ∀ i ∈ xs, i ≤ m ∧ l i ≤ m ∧ r i ≤ m) :
    let v := (plan X b s xs).out
    let n := rowCount b s xs.length
    let W := room b s xs.length m
    let I := input X l r v.2 b n v.1.residual
    let u := runFor program I (fuel v.1.residual.length W)
    I.size ≤ 1+5*xs.length ∧ u.status = .halted ∧
      result u = code v.2 b 1 (Box.Fast.auxiliary X b v.2 n v.1.residual) ∧
      u.time ≤ fuel v.1.residual.length W := by
  let v := (plan X b s xs).out
  let n := rowCount b s xs.length
  let W := room b s xs.length m
  have hf := (Box.Fast.locate_spec X hp hs hd).2.2
  have hn : ∀ i ∈ v.1.residual, v.2 i < n :=
    fun i hi => hf.rows i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
  have hl : v.1.residual.length ≤ xs.length := by
    have := hf.valid.1.perm.length_eq
    rw [List.length_append] at this
    exact Nat.le.intro this
  have ha : ∀ i ∈ v.1.residual, i ≤ W ∧ l i ≤ W ∧ r i ≤ W ∧ v.2 i ≤ W := by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hw i (hf.valid.1.residual_mem hi)
    have := hn i hi
    unfold W room
    unfold n at *
    omega
  obtain ⟨he,hu⟩ := bands_spec h hp (W:=W) (by unfold W room;omega)
    (by unfold W room;omega) hn ha
  exact ⟨he.le.trans (by omega),hu⟩

end DSA.RAM.Recover
