/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplitCode

@[expose] public section

/-!
# Relabeling every intermediate state

The replication order is the order of the encoded objects
followed by increasing copy number. Hence every returned
coordinate has a definite label, including duplicate lifetimes.
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Parameters.Trial

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e : Fin p.Q → ℕ} {c : Caps}

def Spells (c : Caps) (e : Fin p.Q → ℕ) :=
  ∀ i, copies (Code.numbers p) c (Code.encode hr i) = 2^e (tag (Code.queues hr) i)

theorem spells (e : Fin p.Q → ℕ) : Spells hr (options hr e) e := by
  intro i
  simp [copies,Code.encode,entry hr]

theorem empty (hc : Queue.Compatible Y r) : Spells hr [] (initial (Code.queues hr)) := by
  intro i
  have he := initial_eq (Code.queues hr) hc i
  simp only [he,mem]
  rfl

def precision (p : Params) : ℕ := ⌈1/p.a⌉₊

theorem limit_pos (p : Params) : 0 < bound (Code.numbers p) := by
  have := p.queues
  have := p.count
  have := precision_pos (p := p) (Nat.le_ceil (1/p.a))
  change 0 < peakBound p.Q p.M ⌈1/p.a⌉₊
  unfold peakBound maxPieces maxRatio
  positivity

theorem padded (p : Params) :
    maxPieces p.Q (precision p) ≤ Batch.budget (bound (Code.numbers p)) := by
  have ha := precision_pos (p := p) (Nat.le_ceil (1/p.a))
  have hk : maxPieces p.Q (precision p) ≤ bound (Code.numbers p) := by
    have := p.queues
    have := p.count
    apply Nat.le_mul_of_pos_left
    change 0 < 256 * (p.Q*p.M*⌈1/p.a⌉₊^2)^2
    positivity
  apply hk.trans
  unfold Batch.budget
  apply Nat.lt_two_pow_self.le.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2709)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def instanceOf (e : Fin p.Q → ℕ) := relabel (state (Code.queues hr) e) (perm hr e)

theorem table_eq (he : e ≤ initial (Code.queues hr)) (hc : Spells hr c e)
    {pad : ℕ} (hp : maxPieces p.Q (precision p) ≤ pad) :
    table (Code.source Y p r,c) pad = Machine.rows (instanceOf hr e) := by
  let R := Code.queues hr
  let row (i : Copies.Copy (tag R) e) : Row :=
    ((state R e).start i,(state R e).stop i,(state R e).height i)
  have heq : Machine.rows (instanceOf hr e) = (sequence hr e).map row := by
    conv => rhs; rw [← List.ofFn_get (sequence hr e),List.map_ofFn]
    rfl
  rw [heq,table,sequence,List.map_flatMap]
  simp only [Code.objects_eq hr,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have hn : 2^e (tag (Code.queues hr) i) ≤ pad :=
    (Nat.pow_le_pow_right (by decide) ((he _).trans (initial_le R _))).trans
      ((copies_le (p := p) (Nat.le_ceil (1/p.a))).trans hp)
  change duplicate (Code.numbers p) c pad (Code.encode hr i) = _
  rw [duplicate]
  simp only [hc i,capped hn,List.map_map]
  have hu : (2^e (tag (Code.queues hr) i):ℚ) = ↑(2^e (tag (Code.queues hr) i):ℕ) := by push_cast; rfl
  have hw : rounded (Code.numbers p) (Code.encode hr i).2 = (upper R).height i := rfl
  simp only [row,state,Copies.refineBy,Copies.each,Function.comp_def,List.map_const',
    List.length_finRange,hw,← hu]
  rfl

end DSA.Join.BatchPair.SplitCode
