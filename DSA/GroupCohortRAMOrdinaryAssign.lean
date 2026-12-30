/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryPush

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


variable {bs cs : List Key}

def assignHost := set (addr 9 car) (reg 5 - E.lit 1) ▷ set (.lit 11) (owner + E.lit 1) ▷
  set (.lit 12) (attr 10)
def issue := nextBox ▷ assignHost

def hosts (D : Data ι B) (t : Mem) (ys : List ι) (bs : List Key) :=
  ∀ a ∈ ys, ∃ i, ∃ hi : i < bs.length, bs[i] = D.key a ∧ t (loc 9 (D.tag a)) = i

structure Draft (D : Data ι B) (m : Mem) (ys : List ι) (bs : List Key) (t : Mem) : Prop where
  data : Prefix D m D.xs t
  book : Book D bs t
  pages : Pages D ys bs (t 11) (t 12)
  ids : hosts D t ys bs

theorem Draft.tick (h : Draft D m ys bs t) (v : ℕ) : Draft D m ys bs (write t 16 v) := by
  refine ⟨⟨h.data.frame.tick _ (by decide),fun _ hi => (h.data.lines _ hi).low (by decide) _,
    fun _ hi => (h.data.marks _ hi).low (by decide) _⟩,h.book.tick _ (by decide) (by decide),?_,?_⟩
  · rw [write_ne (by decide),write_ne (by decide)];exact h.pages
  · intro i hi
    obtain ⟨j,hj,hk,hl⟩ := h.ids _ hi
    exact ⟨j,hj,hk,(write_ne (by unfold loc;omega) _ _).trans hl⟩

def written (D : Data ι B) (a : ι) (m : Mem) (c : ℕ) :=
  write (write (write m (loc 9 (D.tag a)) (c-1)) 11 (D.group a+1)) 12 (D.index a)

theorem assign_spec (I : Words) (h : Cursor D m a) (ha : Mark D m a)
    (hc : m 5 = j) (hp : 0 < j) (hj : j ≤ D.n) :
    Runs B I assignHost m (written D a m j) 3 := by
  have ha' := D.small a
  have h₁ := (at_loc (I := I) h.car 9).save
    ((register hc).sub (lit 1) hp) ((Nat.sub_le _ _).trans (hj.trans D.count))
  have hu := h.store (j-1) (by decide : 5 ≤ 9 ∧ 9 ≤ 14) ha'
  have h₂ := ((Cursor.owner (I := I) hu).add (lit 1)).assign 11
    ((D.group_bound a).trans_le D.count)
  have hv := hu.tick (D.group a+1) (by decide : 11 ≤ 11 ∧ 11 < 16)
  have he := (ha.other (D.tag a) (j-1) (by decide : 9 < 10 ∨ 11 < 9 ∧ 9 < 32)).low
    (by decide : 11 < 128) (D.group a+1)
  have h₃ := ((at_loc (I := I) hv.car 10).get he.index).assign 12 he.bound
  have hh := h₁.seq (h₂.seq h₃)
  exact hh

theorem assign_prefix (h : Prefix D m D.xs t) (a : ι) (c : ℕ) :
    Prefix D m D.xs (written D a t c) := by
  refine ⟨((h.frame.store _ (by decide) (D.small _)).tick _ (by decide)).tick _ (by decide),
    fun _ hi => (((h.lines _ hi).other _ _ (by decide)).low (by decide) _).low (by decide) _,
    fun _ hi => (((h.marks _ hi).other _ _ (by decide)).low (by decide) _).low (by decide) _⟩

theorem Draft.issue (h : Draft D m ys bs t) (I : Words) (g : Input D m)
    (hc : t 16 = ys.length) (he : D.xs = ys ++ a::zs) :
    ∃ cs v, Runs B I Catalogue.issue t v 9 ∧ v 16 = ys.length ∧ Draft D m (ys++[a]) cs v := by
  obtain ⟨hj,hi⟩ := Cohort.point he
  have ha : a ∈ D.xs := List.mem_of_getElem hi
  have hw : Cursor D t a := ⟨g.preserve h.data.frame,_,hj,hi,hc⟩
  have hn := hj.trans_le D.limit
  have hb := h.pages.size.trans_lt hn
  let cs := extend D a bs (t 11) (t 12)
  let u := next D a t bs.length
  have hu : Prefix D m D.xs u := next_prefix h.data a hb
  obtain ⟨h₁,hb'⟩ := next_spec I hw h.book (h.data.lines _ (D.group_lt a)) (h.data.marks _ ha) hb
  have hh := h.pages.add he
  have hl : cs.length ≤ D.n := hh.size.trans (by simp;omega)
  obtain ⟨hp,hk⟩ := h.pages.end_key a
  have h₂ := assign_spec I (next_cursor hw hb) (hu.marks _ ha) hb'.length hp hl
  have hr := h₁.seq h₂
  refine ⟨cs,written D a u cs.length,hr,?_,assign_prefix hu a _,?_,?_,?_⟩
  · rw [written,write_ne (by decide),write_ne (by decide),write_ne (by unfold loc;omega)]
    exact (next_reg D a t _ (by decide) (by decide)).trans hc
  · exact ((hb'.write _ (by unfold loc;omega) (by intros;unfold loc;omega)).tick _
      (by decide) (by decide)).tick _ (by decide) (by decide)
  · rw [written,write_ne (by decide),write_eq,write_eq]
    exact hh
  · intro i hmem
    rw [written]
    rcases List.mem_append.mp hmem with hmem|hmem
    · have hne : D.tag i ≠ D.tag a := by
        have hs := D.sorted
        rw [he] at hs
        have := (List.pairwise_append.mp hs).2.2 i hmem a List.mem_cons_self
        exact D.tag.injective.ne (by rintro rfl;omega)
      obtain ⟨j,hj,hk,he'⟩ := h.ids i hmem
      obtain ⟨hj',he''⟩ := earlier (D := D) (a := a) (p := t 11) (q := t 12) hj
      refine ⟨j,hj',he''.trans hk,?_⟩
      rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
      exact (next_host D a t _ _).trans he'
    · have he' := List.mem_singleton.mp hmem
      subst i
      exact ⟨cs.length-1,by change 0 < cs.length at hp;omega,hk,
        by rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq]⟩

def issueAll := zero 5 ▷ zero 11 ▷ scan 16 (reg 56) issue

def issueCost (n : ℕ) := 1+(1+(1+(n*11+1)))

theorem issueAll_spec (I : Words) (h : Input D m) (g : Prefix D m D.xs t) :
    ∃ u bs, Runs B I issueAll t u (issueCost D.xs.length) ∧ Draft D m D.xs bs u := by
  let R (j : ℕ) (u : Mem) := u 16 = j ∧ ∃ bs, Draft D m (D.xs.take j) bs u
  have hd : Draft D m [] [] (write (write t 5 0) 11 0) := by
    refine ⟨⟨Frame.tick (Area.set g.frame _ (.inl rfl)) _ (by decide),
      fun _ hi => ((g.lines _ hi).low (by decide) _).low (by decide) _,
      fun _ hi => ((g.marks _ hi).low (by decide) _).low (by decide) _⟩,
      ⟨(write_ne (by decide) _ _).trans (write_eq ..),by simp⟩,
      ⟨by simp,le_rfl,by simp,.inl ⟨write_eq ..,rfl⟩⟩,by simp [hosts]⟩
  have init : R 0 (write (write (write t 5 0) 11 0) 16 0) := ⟨write_eq ..,_,hd.tick _⟩
  have step (j) (hj : j < D.xs.length) (u) (hu : R j u) :
      ∃ v, Runs B I issue u v 9 ∧ v 16 = j ∧ R (j+1) (write v 16 (j+1)) := by
    obtain ⟨hc,bs,hh⟩ := hu
    have he := (List.take_append_drop j D.xs).symm
    rw [List.drop_eq_getElem_cons hj] at he
    have hl := List.length_take_of_le hj.le
    obtain ⟨cs,v,hv,he',ho⟩ := hh.issue I h (hc.trans hl.symm) he
    exact ⟨_,hv,he'.trans hl,write_eq ..,cs,by
      rw [List.take_succ_eq_append_getElem hj];exact ho.tick _⟩
  have test (j) (_ : j ≤ D.xs.length) (u) (hu : R j u) :
      u 16 = j ∧ Term B I u (reg 56) D.xs.length := by
    obtain ⟨hc,bs,hh⟩ := hu
    exact ⟨hc,register (h.preserve hh.data.frame).length⟩
  obtain ⟨u,hu,_,bs,hs⟩ := scanning R test D.members step init
  rw [List.take_length] at hs
  exact ⟨u,bs,((lit 0).assign 5 (Nat.zero_le B)).seq (((lit 0).assign 11
    (Nat.zero_le B)).seq hu),hs⟩

end DSA.RAM.Grouping.Catalogue
