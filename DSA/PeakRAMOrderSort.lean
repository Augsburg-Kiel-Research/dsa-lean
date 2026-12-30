/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderInput

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n B i : ℕ} {S : Sheet n} {m s : Mem} {X : Instance (Fin n)}

def sortKey := E.lit 2 * E.read (reg 102 + E.lit 2) + E.lit 1 - reg 102 / jobs

theorem key_term (hi : i < 2*n) (he : m 102 = i) : Term B S.data m sortKey (S.key i) := by
  have hp : 0 < n := by omega
  have hs : Term B S.data m (.read (reg 102 + E.lit 2)) (S.stamp i) := by
    refine ((register he).add (lit 2)).read (by rw [S.length];omega) ?_
    rw [S.load_eq (by omega),Sheet.field,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel]
  have hx : i/n < 2 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  exact (((lit 2).mul hs).add (lit 1)).sub ((register he).div jobs_term hp)
    ((Nat.le_of_lt_succ hx).trans (Nat.le_add_left _ _))

def prepareKeys := scan 102 amount (set (address + reg 102) sortKey)
def keyCost (n : ℕ) := 1+(2*n*(1+1+1)+1)

structure Keys (S : Sheet n) (s : Mem) (i : ℕ) (m : Mem) : Prop where
  written : ∀ j < i, m (128+24*n+j) = S.key j
  kept : ∀ j < 96, m j = s j

theorem prepare_keys (v : Room S B) (s : Mem) :
    ∃ t, Runs B S.data prepareKeys s t (keyCost n) ∧ Keys S s (2*n) t := by
  have hv := v.jobs
  let R (i : ℕ) (m : Mem) := m 102 = i ∧ Keys S s i m
  have init : R 0 (write s 102 0) := ⟨write_eq ..,fun _ hj => (Nat.not_lt_zero _ hj).elim,
    fun j hj => write_ne (by omega) _ _⟩
  have step (i : ℕ) (hi : i < 2*n) (m : Mem) (h : R i m) :
      ∃ t, Runs B S.data (set (address + reg 102) sortKey) m t 1 ∧
        t 102 = i ∧ R (i+1) (write t 102 (i+1)) := by
    obtain ⟨he,hk⟩ := h
    have hg := ((address_term (B := B) (S := S)).add (register he)).save (key_term hi he) ((v.key _ hi).trans (by omega))
    refine ⟨_,hg,(write_ne (by omega) _ _).trans he,write_eq ..,?_,?_⟩
    · intro j hj
      rw [write_ne (by omega)]
      by_cases hji : j = i
      · subst j;rw [write_eq]
      rw [write_ne (by omega),hk.written _ (by omega)]
    intro j hj
    rw [write_ne (by omega),write_ne (by omega),hk.kept _ hj]
  obtain ⟨t,ht,_,hh⟩ := scanning (b := amount) R (fun _ _ _ h => ⟨h.1,amount_term⟩)
    (by omega) step init
  exact ⟨_,ht,hh⟩

def launch := set (.lit 96) address ▷ set (.lit 97) amount ▷
  set (.lit 98) (E.lit 4 * jobs)
def sort := prepareKeys ▷ launch ▷ VectorSort.sort
def sortCost (n : ℕ) := keyCost n + (3+VectorSort.cost (2*n) (4*n))

def Permuted (e : Events n) (m : Mem) :=
  ∀ i (hi : i < 2*n), m (128+24*n+2*n+i) = Sheet.index (e ⟨i,hi⟩)

theorem sort_run (v : Room S B) (hx : S.respective X) (s : Mem) :
    ∃ (t : Mem) (e : Events n), Runs B S.data sort s t (sortCost n) ∧
      e.Sorted X ∧ Permuted e t ∧ (∀ j < 96, t j = s j) := by
  have hv := v.jobs
  obtain ⟨u,hu,ha⟩ := prepare_keys v s
  let w := write (write (write u 96 (128+24*n)) 97 (2*n)) 98 (4*n)
  have hw : Runs B S.data launch u w 3 := by
    have hu₁ := (address_term (S := S) (m := u)).assign 96 hv
    have hu₂ := (amount_term (S := S) (m := write u 96 (128+24*n)) (B := B)).assign 97 (by omega)
    have hu₃ := ((lit 4).mul (jobs_term (S := S)
      (m := write (write u 96 (128+24*n)) 97 (2*n)) (B := B))).assign 98 (by omega)
    have hw' := hu₁.seq (hu₂.seq hu₃)
    exact hw'
  have hh (i : ℕ) (hi : i < 2*n) : w (128+24*n+i) = S.key i := by
    unfold w
    rw [write_ne (by omega),write_ne (by omega),write_ne (by omega),ha.written _ hi]
  obtain ⟨t,xs,ht,hp,ho,hr,hf⟩ := VectorSort.spec (B := B) (a := 128+24*n) (n := 2*n) (U := 4*n) S.data (by omega) (by omega)
    (m := w) (by simp [w,write]) (by simp [w,write]) (write_eq ..) (by omega) hh v.key
  obtain ⟨e,he,hr'⟩ := Sheet.order hx hp ho
  have hl := hp.length_eq.trans List.length_range
  refine ⟨t,e,hu.seq (hw.seq ht),he,fun i hi => (hr i (by omega)).trans (hr' _ _ hi),?_⟩
  intro j hj
  rw [hf _ (Or.inl (by omega)) (Or.inl (by omega))]
  unfold w
  rw [write_ne (by omega),write_ne (by omega),write_ne (by omega),ha.kept _ hj]

theorem sort_cost (n : ℕ) : sortCost n ≤ 220*(n+1)*(n.size+1) := by
  have h := VectorSort.cost_bound (2*n) (4*n)
  have hg := Exact.product 4 n
  rw [nat_bits,nat_bits,nat_bits,show (4:ℕ).size = 3 by rfl] at hg
  rw [sortCost,keyCost]
  have := Nat.mul_le_mul_right n hg
  nlinarith

end DSA.RAM.Peak.Order
