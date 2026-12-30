/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCursors
public import DSA.BoxRAMStripKey

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Exact.VectorSort (indices)
variable {U : ℕ} {ps : Strips.Records} {key : ℕ → ℕ} {rel : ℕ × ℕ → ℕ × ℕ → Bool}

theorem indexed_spec (h : Term B I m e n)
    (step : ∀ i (_hi : i < n), ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Fills B I c t (key i) j)
    (upper : ∀ t, ReadOnly m t → Term B I t f U)
    (hu : U ≤ B) (hb : ∀ i < n, key i ≤ U)
    (hd : Slot d := by decide) (he : Fit e := by decide) (hf : Fit f := by decide) :
    Produces B I (order d e f c) m (orderCost n U j) (dest d)
      (fun u => Vector u d (indices key n U.size)) := by
  let ks := (List.range n).map key
  have heq : ks.length = n := by simp [ks]
  have hv (i : ℕ) (hi : i < ks.length) : ks[i] = key i := by simp [ks]
  have h₀ := order_spec (c:=c) (key:=key) (j:=j) (h.eq heq.symm)
    (fun i hi t ht hj _ => by
      rw [hv i hi]
      exact step i (hi.trans_eq heq) t ht (register hj))
    upper hu hv (fun i hi => hb i (hi.trans_eq heq)) hd he hf
  rw [heq] at h₀
  exact h₀

def record (ps : Strips.Records) (i : ℕ) := ps[i]?.getD (0,0)

theorem record_get (hi : i < ps.length) : record ps i = ps[i] := by
  simp [record,List.getElem?_eq_getElem hi]

theorem record_range (ps : Strips.Records) : (List.range ps.length).map (record ps) = ps := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,record_get hj]

theorem stable_records (hb : ∀ i < ps.length, key i ≤ U)
    (hr : ∀ i (hi : i < ps.length) j (hj : j < ps.length),
      decide (key i ≤ key j) = rel ps[i] ps[j]) :
    (indices key ps.length U.size).map (fun i => (record ps i).1) =
      (ps.mergeSort rel).map Prod.fst := by
  rw [order_eq_merge hb]
  have hh := List.map_mergeSort (r:=fun i j => decide (key i ≤ key j))
    (s:=rel) (f:=record ps) (l:=List.range ps.length) (by
      intro i hi j hj
      rw [record_get (List.mem_range.mp hi),record_get (List.mem_range.mp hj)]
      exact hr i _ j _)
  rw [record_range] at hh
  rw [← hh,List.map_map]
  rfl

theorem pair_left (hi : i < ps.length) :
    (pairWords ps)[2*i]'(by rw [pairWords_length];omega) = ps[i].1 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons z ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hh : i < ps.length := by simpa using hi
      simpa only [pairWords,List.flatMap_cons,List.cons_append,List.nil_append,
        Nat.mul_succ,List.getElem_cons_succ] using ih hh

theorem pair_right (hi : i < ps.length) :
    (pairWords ps)[2*i+1]'(by rw [pairWords_length];omega) = ps[i].2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons z ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hh : i < ps.length := by simpa using hi
      simpa only [pairWords,List.flatMap_cons,List.cons_append,List.nil_append,
        Nat.mul_succ,List.getElem_cons_succ] using ih hh

def project := tab 161 (length 159) (put (entry 158 (E.lit 2 * entry 159 (reg 1))))

theorem project_spec (hx : Vector m 158 (pairWords ps))
    (hy : Vector m 159 (indices key ps.length U.size)) (hw : ∀ z ∈ ps, z.1 ≤ B)
    (hb : ∀ i < ps.length, key i ≤ U)
    (hr : ∀ i (hi : i < ps.length) j (hj : j < ps.length),
      decide (key i ≤ key j) = rel ps[i] ps[j]) (I : Words) :
    Produces B I project m (tabCost ps.length 1) (dest 161)
      (fun u => Vector u 161 ((ps.mergeSort rel).map Prod.fst)) := by
  rw [← stable_records hb hr]
  have ht := map_spec (I:=I) (B:=B) (j:=1) (f:=fun i => (record ps i).1)
    (c:=put (entry 158 (E.lit 2 * entry 159 (reg 1)))) hy (fun i hi u hread _ he => by
      have hh := VectorSort.member.mp (List.getElem_mem hi)
      rw [record_get hh]
      exact fill (((hread.vector hx).entry ((lit 2).mul he)
        (by rw [pairWords_length];omega)).eq (pair_left hh)) (hw _ (List.getElem_mem hh)))
    (d:=161)
  rw [VectorSort.length] at ht
  exact ht

end DSA.RAM.UnitHeap
