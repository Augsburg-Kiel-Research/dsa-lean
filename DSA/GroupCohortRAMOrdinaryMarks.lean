/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryLine

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


def recordMarks := set (addr 10 car) (lookup 7 / reg 0) ▷ set (addr 11 car) (lookup 7 % reg 0)
def markItem := recordMarks ▷ gather

structure Mark (D : Data ι B) (m : Mem) (a : ι) : Prop where
  index : m (loc 10 (D.tag a)) = D.index a
  bottom : Code D.s (D.offset a) (m (loc 11 (D.tag a)))
  bound : D.index a ≤ B

theorem Mark.low (h : Mark D m a) (hi : i < 128) (x : ℕ) : Mark D (write m i x) a := by
  obtain ⟨hl,hr,hs⟩ := h
  constructor <;> (try simp only [write_ne (by unfold loc;omega : loc 10 (D.tag a) ≠ i),
    write_ne (by unfold loc;omega : loc 11 (D.tag a) ≠ i)]) <;> assumption

theorem Mark.other (h : Mark D m a) (i x : ℕ) (hd : d < 10 ∨ 11 < d ∧ d < 32) :
    Mark D (write m (loc d i) x) a := by
  obtain ⟨hl,hr,hs⟩ := h
  constructor <;> (try simp only [write_ne (by unfold loc;omega : loc 10 (D.tag a) ≠ loc d i),
    write_ne (by unfold loc;omega : loc 11 (D.tag a) ≠ loc d i)]) <;> assumption

theorem Mark.after (h : Mark D m a) (b : ι) : Mark D (gathered D m b) a :=
  ((h.other _ _ (by decide)).other _ _ (by decide)).other _ _ (by decide)

theorem bottom_code (h : Input D m) {v : ℕ} (he : Code D.s (D.weight a) v) :
    Code D.s (D.offset a) (v % m 0) := by
  have hh : Code D.s ((D.index a:ℚ)*D.H) (D.index a * m 0) := by
    unfold Code
    rw [mul_left_comm,show (D.s:ℚ)*D.H = m 0 from h.cap,Nat.cast_mul]
  have hid : v / m 0 = D.index a := he.div h.cap D.scale
  have hl := Nat.div_mul_le_self v (m 0)
  rw [hid] at hl
  have hm := he.sub hh ((hh.le he D.scale).mp hl)
  rw [Nat.mod_eq_sub_mul_div,hid,Nat.mul_comm]
  exact hm

def marked (D : Data ι B) (m : Mem) (a : ι) :=
  write (write m (loc 10 (D.tag a)) (D.index a)) (loc 11 (D.tag a))
    (m (loc 7 (D.group a)) % m 0)

structure Prefix (D : Data ι B) (m : Mem) (ys : List ι) (t : Mem) : Prop where
  frame : Frame D m t
  lines : ∀ j < D.k, Line D ys t j
  marks : ∀ i ∈ ys, Mark D t i

theorem Prefix.start (h : Prefix D m ys t) (I : Words) (hc : Cursor D t a)
    (he : D.xs = ys ++ a::zs) :
    Runs B I recordMarks t (marked D t a) 2 ∧ Frame D m (marked D t a) ∧
      Cursor D (marked D t a) a ∧ (∀ j < D.k, Line D ys (marked D t a) j) ∧
      ∀ i ∈ ys++[a], Mark D (marked D t a) i := by
  have hg := hc.input
  have ha := D.small a
  have hh := h.lines _ (D.group_lt a)
  have he' : Code D.s (D.weight a) (t (loc 7 (D.group a))) := by
    rw [Data.weight_eq he]
    exact hh.sum
  have hi : t (loc 7 (D.group a)) / t 0 = D.index a := he'.div hg.cap D.scale
  have hp := hg.cap_pos
  have hsub : ys.Sublist D.xs := by rw [he];exact List.sublist_append_left ..
  have hb : D.index a ≤ B := by
    rw [← hi]
    exact (Nat.div_le_self _ _).trans ((scaled D.scale hh.sum (D.sum_le hsub _)).trans D.unit)
  have hu := ((((at_loc (I := I) hc.owner 7).get rfl).div (register (i := 0) rfl) hp).eq hi)
  have h₁ := (at_loc hc.car 10).save hu hb
  have hv := hc.store (D.index a) (by decide : 5 ≤ 10 ∧ 10 ≤ 14) ha
  have hr := ((at_loc (I := I) hv.owner 7).get (write_ne (by unfold loc;omega) _ _)).mod
    (register (i := 0) (write_ne (by unfold loc;omega) _ _)) hp
  have h₂ := (at_loc hv.car 11).save hr ((Nat.mod_lt _ hp).le.trans hg.cap_le)
  have hw := h₁.seq h₂
  refine ⟨hw,(h.frame.store _ (by decide) ha).store _ (by decide) ha,
    hv.store _ (by decide) ha,fun _ hj =>
      ((h.lines _ hj).other _ _ (by decide)).other _ _ (by decide),?_⟩
  intro i hi
  unfold marked
  rcases List.mem_append.mp hi with hi|hi
  · have hn : D.tag i ≠ D.tag a := by
      have hh := D.sorted
      rw [he] at hh
      have ho := (List.pairwise_append.mp hh).2.2 i hi a List.mem_cons_self
      exact D.tag.injective.ne (by rintro rfl;omega)
    obtain ⟨hl,hr,hs⟩ := h.marks i hi
    constructor
    · rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),hl]
    · rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
      exact hr
    · exact hs
  · rw [List.mem_singleton.mp hi]
    exact ⟨(write_ne (by unfold loc;omega) _ _).trans (write_eq ..),
      by rw [write_eq];exact bottom_code hg he',hb⟩

theorem Prefix.extend (h : Prefix D m ys t) (I : Words) (g : Input D m)
    (hj : t 16 = ys.length) (he : D.xs = ys ++ a::zs) :
    ∃ v, Runs B I markItem t v 7 ∧ v 16 = ys.length ∧
      Prefix D m (ys++[a]) (write v 16 (ys.length+1)) := by
  obtain ⟨hv,he'⟩ := Cohort.point he
  have hc : Cursor D t a := ⟨g.preserve h.frame,_,hv,he',hj⟩
  obtain ⟨h₁,hf,hu,hl,hm⟩ := h.start I hc he
  have hs : (ys++[a]).Sublist D.xs := by
    rw [he,show ys ++ a::zs = (ys++[a])++zs by simp]
    exact List.sublist_append_left ..
  have h₂ := gather_run I hu (hl _ (D.group_lt a)) hs
  have hg := D.group_bound a
  have hh := h₁.seq h₂
  refine ⟨_,hh,?_,(((hf.store _ (by decide) hg).store _ (by decide) hg).store _
    (by decide) hg).tick _ (by decide),fun _ h => (gathered_line hu (hl _ h)).low (by decide) _,
    fun _ hi => ((hm _ hi).after a).low (by decide) _⟩
  rw [gathered,lineSet_unchanged (by unfold loc;omega) (by unfold loc;omega) (by unfold loc;omega)]
  rw [marked,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),hj]

def markAll := resetGroups ▷ scan 16 (reg 56) markItem
def markCost (k l : ℕ) := 1+(k*5+1)+(1+(l*9+1))

theorem markAll_spec (I : Words) (h : Input D m) :
    ∃ t, Runs B I markAll m t (markCost D.k D.xs.length) ∧ Prefix D m D.xs t := by
  obtain ⟨u,hu,hf,hl⟩ := resetGroups_spec I h
  let R (j : ℕ) (t : Mem) := t 16 = j ∧ Prefix D m (D.xs.take j) t
  have init : R 0 (write u 16 0) :=
    ⟨write_eq ..,hf.tick _ (by decide),fun _ hj => (hl _ hj).low (by decide) _,by simp⟩
  have step (j) (hj : j < D.xs.length) (t) (ht : R j t) :
      ∃ v, Runs B I markItem t v 7 ∧ v 16 = j ∧ R (j+1) (write v 16 (j+1)) := by
    have he := (List.take_append_drop j D.xs).symm
    rw [List.drop_eq_getElem_cons hj] at he
    have hh := List.length_take_of_le hj.le
    obtain ⟨v,hv,he',ho⟩ := ht.2.extend I h (ht.1.trans hh.symm) he
    rw [hh] at he' ho
    exact ⟨_,hv,he',write_eq ..,by rw [List.take_succ_eq_append_getElem hj];exact ho⟩
  obtain ⟨t,ht,_,hs⟩ := scanning (b := reg 56) R (fun _ _ _ ht =>
    ⟨ht.1,register (h.preserve ht.2.frame).length⟩) D.members step init
  rw [List.take_length] at hs
  exact ⟨t,hu.seq ht,hs⟩


end DSA.RAM.Grouping.Catalogue
