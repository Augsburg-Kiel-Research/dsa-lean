/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPoly
public import DSA.JoinUpperProgram
public import DSA.FastNormalization

@[expose] public section

/-!
# From a queue tape to the encoded batch input

Number the distinct labels by first looking them up in the
deduplicated label list. This only uses equality on the binary
keys. Normalize by the peak computed after the queue reduction.
-/
namespace DSA.Join.BatchPair.Tape
open Batch Machine Finset

def numbers (M : ℕ → ℕ) (d : ℕ) : Code.Numbers := (1/(accuracy d:ℚ),count d,M d)

def ids (l : List Queue.Global.Label) := l.map fun i => l.dedup.idxOf i

def batch (M : ℕ → ℕ) (d : ℕ) (s : Reduction.Source) : Code.Source :=
  (numbers M d,Reduction.normalizeRows (Queue.Global.construct s),ids (Queue.Global.identify s))

def recover (M : ℕ → ℕ) (d pad : ℕ) (s : Reduction.Source) :=
  Queue.Global.restore (s,Reduction.scaleAddresses (Machine.peak (Queue.Global.construct s))
    (Code.program (batch M d s) pad).2)

def run (M : ℕ → ℕ) (d pad : ℕ) (x : Machine.Data) :=
  if x.2.isEmpty then [] else
    Machine.finish (x.2,recover M d pad (4*d,Near.quarter d,x.2))

variable {M : ℕ → ℕ} {d n : ℕ}

theorem precision_ge (hd : 0 < d) : 128 ≤ accuracy d :=
  Nat.le_mul_of_pos_right _ hd

def params (M : ℕ → ℕ) (hd : 0 < d) (hm : 0 < M d) : Params where
  a := 1/(accuracy d:ℚ)
  Q := count d
  M := M d
  pos := one_div_pos.mpr (Nat.cast_pos.mpr ((by decide : 0 < 128).trans_le (precision_ge hd)))
  lim := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((by decide : 100 ≤ 128).trans (precision_ge hd)))
  queues := Nat.succ_pos _
  count := hm

theorem degree_eq (hd : 0 < d) (hm : 0 < M d) : (params M hd hm).D = degree M d := by
  change ⌈(count d:ℚ)*M d/(1/(accuracy d:ℚ))^2⌉₊ = _
  rw [one_div,inv_pow,div_inv_eq_mul,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,Nat.ceil_natCast]
  rfl

theorem label_number {r : Fin n → Queue.Global.Label}
    {Q : ℕ} (h : (univ.image r).card ≤ Q) :
    ∃ t : Fin n → Fin Q, ids (List.ofFn r) = List.ofFn (fun i => (t i).val) ∧
      ∀ i j, t i = t j → r i = r j := by
  let l := (List.ofFn r).dedup
  have he : l.toFinset = univ.image r := by ext; simp [l,List.mem_ofFn]
  have hl : l.length ≤ Q := by rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]; rwa [he]
  have hr (i : Fin n) : r i ∈ l := List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨fun i => ⟨l.idxOf (r i),(List.idxOf_lt_length_iff.mpr (hr i)).trans_le hl⟩,?_,?_⟩
  · rw [ids,List.map_ofFn]
    rfl
  · intro i j h
    exact (List.idxOf_inj (hr i)).mp (congrArg Fin.val h)

variable [Nonempty (Fin n)] {Z : Instance (Fin n)} {r : Fin n → Queue.Global.Label}

theorem batch_eq (hd : 0 < d) (hm : 0 < M d) (s : Reduction.Source)
    (hc : Queue.Global.construct s = Machine.rows Z)
    (hi : Queue.Global.identify s = List.ofFn r)
    (hl : Queue.Global.Limits (4*d) Z r) :
    ∃ t : Fin n → Fin (params M hd hm).Q,
      Queue.Compatible (normalize Z) t ∧
      batch M d s = Code.source (normalize Z) (params M hd hm) t := by
  obtain ⟨_,_,_,_,ht,hq⟩ := hl
  obtain ⟨t,he,hu⟩ := label_number (hq.trans (Nat.le_succ _))
  refine ⟨t,?_,?_⟩
  · intro i j hj
    obtain ⟨hw,hf⟩ := ht i j (hu _ _ hj)
    exact ⟨congrArg (Z.peak⁻¹ * ·) hw,hf⟩
  · rw [batch,hc,hi,he,Reduction.normalizeRows_eq]
    rfl

end DSA.Join.BatchPair.Tape
