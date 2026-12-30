/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryBook

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


variable {bs cs : List Key}

def appendBox :=
  set (addr 12 (reg 5)) (lookup 5) ▷ set (addr 13 (reg 5)) (lookup 6) ▷
  set (addr 14 (reg 5)) (reg 0) ▷ inc 5

def test := conjunction (branch .equal (reg 11) (owner + E.lit 1))
  (branch .equal (reg 12) (attr 10))

def nextBox := test .skip appendBox

def appendAt (m : Mem) (j l h c : ℕ) :=
  write (write (write (write m (loc 12 j) l) (loc 13 j) h) (loc 14 j) c) 5 (j+1)

def appended (D : Data ι B) (a : ι) (m : Mem) (j : ℕ) :=
  appendAt m j (m (loc 5 (D.group a))) (m (loc 6 (D.group a))) (m 0)

def next (D : Data ι B) (a : ι) (m : Mem) (j : ℕ) :=
  if same D a (m 11) (m 12) then m else appended D a m j

theorem append_spec (I : Words) (h : Cursor D m a) (hc : m 5 = j)
    (hl : Line D D.xs m (D.group a)) (hj : j < D.n) :
    Runs B I appendBox m (appended D a m j) 4 := by
  let l := m (loc 5 (D.group a))
  let r := m (loc 6 (D.group a))
  let m₁ := write m (loc 12 j) l
  let m₂ := write m₁ (loc 13 j) r
  let m₃ := write m₂ (loc 14 j) (m 0)
  have he₁ : m₁ 5 = j := (write_ne (by unfold loc;omega) _ _).trans hc
  have he₂ : m₂ 5 = j := (write_ne (by unfold loc;omega) _ _).trans he₁
  have he₃ : m₃ 5 = j := (write_ne (by unfold loc;omega) _ _).trans he₂
  have h₁ := (at_loc (register hc) 12).save ((at_loc (I := I) h.owner 5).get rfl)
    (hl.bounded.1.trans D.high)
  have hh := h.store l (by decide : 5 ≤ 12 ∧ 12 ≤ 14) hj
  have h₂ := (at_loc (register he₁) 13).save ((at_loc (I := I) hh.owner 6).get
    (write_ne (by unfold loc;omega) _ _)) (hl.bounded.2.trans D.high)
  have hz : m₂ 0 = m 0 := (write_ne (by unfold loc;omega) _ _).trans
    (write_ne (by unfold loc;omega) _ _)
  have h₃ := (at_loc (register (I := I) he₂) 14).save (register hz) h.input.cap_le
  have he := h₁.seq (h₂.seq (h₃.seq (bump he₃ (hj.trans_le D.count))))
  exact he

theorem append_pos {l h c : ℕ} (hj : i ≠ 5) (h₁ : i ≠ loc 12 j)
    (h₂ : i ≠ loc 13 j) (h₃ : i ≠ loc 14 j) :
    appendAt m j l h c i = m i := by
  rw [appendAt,write_ne hj,write_ne h₃,write_ne h₂,write_ne h₁]

theorem next_reg (D : Data ι B) (a : ι) (m : Mem) (j : ℕ) (hi : i < 128) (hi' : i ≠ 5) :
    next D a m j i = m i := by
  unfold next
  split
  · rfl
  · exact append_pos hi' (by unfold loc;omega) (by unfold loc;omega) (by unfold loc;omega)

theorem next_host (D : Data ι B) (a : ι) (m : Mem) (j i : ℕ) :
    next D a m j (loc 9 i) = m (loc 9 i) := by
  unfold next
  split
  · rfl
  · exact append_pos (by unfold loc;omega) (by unfold loc;omega)
      (by unfold loc;omega) (by unfold loc;omega)

theorem next_cursor (h : Cursor D m a) (hj : j < D.n) : Cursor D (next D a m j) a := by
  unfold next
  split
  · exact h
  · exact (((h.store _ (by decide) hj).store _ (by decide) hj).store _ (by decide) hj).count _

theorem next_prefix (h : Prefix D t D.xs m) (a : ι) (hj : j < D.n) :
    Prefix D t D.xs (next D a m j) := by
  unfold next
  split
  · exact h
  · refine ⟨Area.set (((h.frame.store _ (by decide) hj).store _ (by decide) hj).store _
      (by decide) hj) _ (.inl rfl),?_,?_⟩
    · intro i hi
      exact ((((h.lines i hi).other _ _ (by decide)).other _ _ (by decide)).other _
        _ (by decide)).low (by decide) _
    · intro i hi
      exact ((((h.marks i hi).other _ _ (by decide)).other _ _ (by decide)).other _
        _ (by decide)).low (by decide) _

theorem Book.add (h : Book D bs m) (hc : Cursor D m a) (hl : Line D D.xs m (D.group a)) :
    Book D (bs++[D.key a]) (appended D a m bs.length) := by
  constructor
  · simp [appended,appendAt,write_eq]
  intro i hi
  by_cases hh : i < bs.length
  · rw [List.getElem_append_left hh]
    have he (d : ℕ) (hd : d < 32) : appended D a m bs.length (loc d i) = m (loc d i) :=
      append_pos (by unfold loc;omega) (by unfold loc;omega) (by unfold loc;omega)
        (by unfold loc;omega)
    obtain ⟨hx,hy,hz⟩ := h.boxes i hh
    constructor <;> simp only [he 12 (by decide),he 13 (by decide),he 14 (by decide)] <;> assumption
  have he : i = bs.length := by simp at hi;omega
  subst i
  rw [List.getElem_append_right le_rfl]
  simp only [Nat.sub_self,List.getElem_cons_zero]
  unfold appended appendAt
  constructor
  · rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_eq]
    exact hl.left
  · rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq]
    exact hl.right
  · rw [write_ne (by unfold loc;omega),write_eq]
    exact hc.input.cap

theorem next_spec (I : Words) (h : Cursor D m a) (hb : Book D bs m)
    (hl : Line D D.xs m (D.group a)) (ha : Mark D m a) (hj : bs.length < D.n) :
    Runs B I nextBox m (next D a m bs.length) 6 ∧
      Book D (extend D a bs (m 11) (m 12)) (next D a m bs.length) := by
  have ht := ((register (i := 11) rfl).equal ((Cursor.owner (I := I) h).add (lit 1))).and
    ((register (i := 12) rfl).equal ((at_loc h.car 10).get ha.index))
  unfold next extend
  split
  next he =>
    have hh := ht.use (d := appendBox) he ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 4))
    exact ⟨hh,hb⟩
  next he =>
    have hh := ht.miss (c := Block.skip) he (append_spec I h hb.length hl hj)
    exact ⟨hh,hb.add h hl⟩

end DSA.RAM.Grouping.Catalogue
