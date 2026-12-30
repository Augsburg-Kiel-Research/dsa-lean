/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalMap

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def boxTime (d : ℕ) := lookup d (reg 65) / reg 60
def ownTime (d : ℕ) := lookup d (lookup 18 (reg 65)) / reg 60

def select (d : ℕ) (u v : E) :=
  branch .less (reg 65) (reg 5) (record d u) (record d v)

def left := select 19 (boxTime 12) (ownTime 3)
def right := select 20 (boxTime 13) (ownTime 4)
def height := select 21 (reg 61) (lookup 31 (lookup 18 (reg 65)))
def merge := scan 65 (reg 66) (left ▷ right ▷ height)
def mergeCost (N : ℕ) := 1+(N*(6+1+1)+1)

set_option maxRecDepth 8192 in
theorem read_row (I : Words) (v : F.Room B) (h : Indexed F m)
    (k : Fin N) (he : m 65 = k.val) :
    Runs B I left m (write m (loc 19 k.val) (F.left k)) 2 ∧
    Runs B I right m (write m (loc 20 k.val) (F.right k)) 2 ∧
    Runs B I height m (write m (loc 21 k.val) (F.height k)) 2 := by
  have hr := register (B := B) (I := I) he
  have hb := hr.lt (register h.input.boxes)
  have hw := register (B := B) (I := I) h.input.scale
  have hl := (v.endpoints k).1.le.trans (Nat.le_of_succ_le v.count)
  have hg := (v.endpoints k).2.le.trans (Nat.le_of_succ_le v.count)
  by_cases hk : k.val < b
  · obtain ⟨hl',hg',hh'⟩ := v.box k hk
    have hu := ((readAt hr (h.input.first ⟨k.val,hk⟩)).div hw v.scale).eq
      ((Nat.mul_div_cancel_left _ v.scale).trans hl'.symm)
    have hv := ((readAt hr (h.input.last ⟨k.val,hk⟩)).div hw v.scale).eq
      ((Nat.mul_div_cancel_left _ v.scale).trans hg'.symm)
    have h₁ := hb.use (d := record 19 (ownTime 3)) hk ((at_loc hr 19).save hu hl)
    have h₂ := hb.use (d := record 20 (ownTime 4)) hk ((at_loc hr 20).save hv hg)
    have h₃ := hb.use (d := record 21 (lookup 31 (lookup 18 (reg 65)))) hk ((at_loc hr 21).save (register (h.input.common.trans hh'.symm)) (v.heights _))
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨i,hi,hk',hl',hg',hh'⟩ := v.rest k (Nat.le_of_not_gt hk)
  have hx : m (loc 18 k.val) = i.val := by rw [hk',h.inverse i hi]
  have hc := readAt hr hx
  have hu := ((readAt hc (h.input.starts i)).div hw v.scale).eq
    ((Nat.mul_div_cancel_left _ v.scale).trans hl'.symm)
  have hv := ((readAt hc (h.input.stops i)).div hw v.scale).eq
    ((Nat.mul_div_cancel_left _ v.scale).trans hg'.symm)
  have h₁ := hb.miss (c := record 19 (boxTime 12)) hk ((at_loc hr 19).save hu hl)
  have h₂ := hb.miss (c := record 20 (boxTime 13)) hk ((at_loc hr 20).save hv hg)
  have h₃ := hb.miss (c := record 21 (reg 61)) hk ((at_loc hr 21).save (readAt hc ((h.input.code i).trans hh'.symm)) (v.heights _))
  exact ⟨h₁,h₂,h₃⟩

structure Merging (F : Table n b N) (i : ℕ) (m : Mem) : Prop where
  data : Indexed F m
  current : m 65 = i
  earlier : ∀ k : Fin N, k.val < i → m (loc 19 k.val) = F.left k ∧
    m (loc 20 k.val) = F.right k ∧ m (loc 21 k.val) = F.height k

theorem merge_step (I : Words) (v : F.Room B) (h : Merging F i m) (hi : i < N) :
    ∃ t, Runs B I (left ▷ right ▷ height) m t 6 ∧ t 65 = i ∧
      Merging F (i+1) (write t 65 (i+1)) := by
  let k : Fin N := ⟨i,hi⟩
  let u := write m (loc 19 i) (F.left k)
  let r := write u (loc 20 i) (F.right k)
  let t := write r (loc 21 i) (F.height k)
  have he : u 65 = i := (write_ne (by unfold loc;omega) _ _).trans h.current
  have hr : r 65 = i := (write_ne (by unfold loc;omega) _ _).trans he
  have ht : t 65 = i := (write_ne (by unfold loc;omega) _ _).trans hr
  have hu : Indexed F u := h.data.change _ _ (.inr ⟨19,i,rfl,by decide,by decide⟩)
  have hv : Indexed F r := hu.change _ _ (.inr ⟨20,i,rfl,by decide,by decide⟩)
  have hw : Indexed F t := hv.change _ _ (.inr ⟨21,i,rfl,by decide,by decide⟩)
  have ha := (read_row I v h.data k h.current).1
  have hb := (read_row I v hu k he).2.1
  have hc := (read_row I v hv k hr).2.2
  have hh := ha.seq (hb.seq hc)
  refine ⟨t,hh,ht,hw.change _ _ (.inl (.inl rfl)),write_eq ..,?_⟩
  intro l hl
  have hp (d : ℕ) (hd : d ≤ 21) (hne : l.val ≠ i) :
      write t 65 (i+1) (loc d l.val) = m (loc d l.val) := by
    unfold t r u
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
  by_cases he' : l.val = i
  · have hl' : l = k := Fin.ext he'
    subst l
    unfold t r u
    simp only [k]
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_eq,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq,
      write_ne (by unfold loc;omega),write_eq]
    exact ⟨rfl,rfl,rfl⟩
  rw [hp 19 (by decide) he',hp 20 (by decide) he',hp 21 (by decide) he']
  exact h.earlier l (by omega)

theorem merge_run (I : Words) (v : F.Room B) (h : Indexed F m) :
    ∃ t, Runs B I merge m t (mergeCost N) ∧ Merging F N t :=
  scanning (Merging F) (fun _ _ _ a => ⟨a.current,register a.data.count⟩) v.length
    (fun _ hi _ a => merge_step I v a hi)
    ⟨h.change _ _ (.inl (.inl rfl)),write_eq ..,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

end DSA.RAM.Peak.Nominal
