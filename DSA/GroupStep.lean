/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRead

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}

variable {tag : ι ↪ ℕ} {u : ι} {v : Mem} {N R : ℕ} {xs : List ι}
variable [DecidableEq ι] {f : ι → ℕ} {old : ℕ → ℚ}

theorem count_drop (X : Instance ι) (τ : ℚ) (k : ℕ) (f : ι → ℕ)
    (old : ℕ → ℚ) (xs : List ι) (i : ℕ) :
    (place X τ k f old (xs.drop i)).count ≤ (place X τ k f old xs).count := by
  induction xs generalizing i with
  | nil => simp
  | cons u xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.drop_succ_cons]
      apply (ih i).trans
      rw [place]
      simp only [Table.put]
      split <;> omega

def pickFit := pick ▷ fitOne

theorem pickFit_spec (I : Words) (h : Board s τ tag t m) (hg : Feed X s N B tag xs m)
    (hs : 0 < s) (ht : X.height u ≤ τ^18) (hn : N ≤ B)
    (hb : t.count ≤ R) (hR : R < B) (ha : m 0 ≤ B)
    (hi : i < xs.length) (hj : m 6 = i)
    (he : xs[xs.length-(i+1)]'((by omega)) = u) :
    ∃ n, Runs B I pickFit m n (2*R+9) ∧ n 6 = i ∧ Preserved R N m n ∧
      Board s τ tag (t.put u (t.next (τ^18) (X.height u)) (X.height u)) n := by
  obtain ⟨hp,hu,hc⟩ := pick_spec I hg hn hi hj he
  let a := picked m (tag u)
  have hc' : Code s (X.height u) (a 2) := by
    unfold a picked
    rw [write_eq]
    exact hc
  have he' : a 4 = tag u := (write_ne (by decide : 4 ≠ 2) ..).trans (write_eq ..)
  have hk : Board s τ tag t a :=
    (h.write_tmp (by decide) (by decide) _).write_tmp (by decide) (by decide) _
  obtain ⟨n,hr,hd,hw⟩ := fitOne_spec I hk he' hc' hs ht (hb.trans_lt hR)
    ((hk.cap.unique h.cap).trans_le ha)
  have htrace := hp.seq hr
  refine ⟨n,htrace.weaken (by omega),?_,?_,hd⟩
  · rw [hw 6 (by decide) (by intros;unfold loc;omega) (by unfold loc;omega)]
    unfold a picked
    rw [write_ne (by decide : 6 ≠ 2),write_ne (by decide : 6 ≠ 4),hj]
  intro j hj
  obtain ⟨h1,h2,h3,h4,_,hl,hv⟩ := hj
  by_cases hz : j = 0
  · subst j
    exact hd.cap.unique h.cap
  rw [hw j (by omega) (fun l h => hl l (by omega)) (he'.symm ▸ hv _ hu)]
  unfold a picked
  rw [write_ne h2,write_ne h4]

end DSA.RAM.Grouping
