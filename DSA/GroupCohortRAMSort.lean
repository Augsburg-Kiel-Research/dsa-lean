/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMState

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι] {c : Cmd}

def Data.pos (D : Data ι B) (i : ι) := D.xs.idxOf i

def By (D : Data ι B) (f : ι → ℕ) (i j : ι) :=
  f i < f j ∨ (f i = f j ∧ D.pos i < D.pos j)

def InOrder (D : Data ι B) (m : Mem) (ys : List ι) :=
  VectorSort.Arr m (D.a+D.xs.length) (ys.map D.pos)

def slot := reg 96 + reg 16
def atSlot (i : E) := E.get (reg 96 + reg 13 + i)
def sorted (i : E) := label (atSlot i)

theorem InOrder.atSlot (h : InOrder D m ys) (g : Input D m)
    {e : E} (he : Term B I m e j) (hj : j < ys.length) :
    Term B I m (Cohort.atSlot e) (D.pos ys[j]) := by
  have hh := h j (by simpa using hj)
  rw [List.getElem_map] at hh
  exact (((register g.base).add (register g.count)).add he).get hh

theorem InOrder.select (h : InOrder D m ys) (g : Input D m) (hp : ys.Perm D.xs)
    {e : E} (he : Term B I m e j) (hj : j < ys.length) :
    Term B I m (sorted e) (D.tag ys[j]) := by
  have hm : D.pos ys[j] < D.xs.length :=
    List.idxOf_lt_length_iff.mpr (hp.mem_iff.mp (List.getElem_mem _))
  exact (g.label (h.atSlot g he hj) hm).eq (congrArg D.tag (List.getElem_idxOf hm))

theorem InOrder.write (h : InOrder D m ys) (hi : i < D.a) (v : ℕ) :
    InOrder D (Exact.write m i v) ys := VectorSort.Arr.write h i v (by omega)

theorem Data.pos_lt (D : Data ι B) {i : ι} (hi : i ∈ D.xs) : D.pos i < D.xs.length :=
  List.idxOf_lt_length_iff.mpr hi

theorem Data.pos_order (D : Data ι B) : D.xs.Pairwise (fun i j => D.pos i < D.pos j) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [Data.pos,D.nodup.idxOf_getElem] using hij

def Stored (D : Data ι B) (f : ι → ℕ) (t : Mem) :=
  ∀ i ∈ D.xs, t (D.a+D.pos i) = f i

theorem Stored.write (h : Stored D f m) (hi : i < D.a) (v : ℕ) : Stored D f (Exact.write m i v) := by
  intro j hj
  rw [write_ne (by omega),h j hj]

theorem decode (h : Input D m) (hh : ∀ i ∈ D.xs, f i ≤ D.cap)
    (he : ∀ j (hj : j < D.xs.length), m (D.a+j) = f D.xs[j]) (I : Words)
    (hc : m 97 = D.xs.length) (hu : m 98 = D.cap) :
    ∃ t ys, Runs B I VectorSort.sort m t (VectorSort.cost D.xs.length D.cap) ∧
      Frame D Empty m t ∧ Stored D f t ∧ InOrder D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (By D f) := by
  let F (i : ℕ) := m (D.a+i)
  have hk (i) (hi : i < D.xs.length) : F i ≤ D.cap := by
    rw [show F i = _ from he i hi]
    exact hh _ (List.getElem_mem _)
  have ha := D.space
  obtain ⟨t,ht,ho,hf⟩ := VectorSort.stable_spec I D.len D.bound h.base hc hu
    (by omega) (fun _ _ => rfl) hk
  let as := VectorSort.indices F D.xs.length D.cap.size
  have hp : as.Perm (List.range D.xs.length) := VectorSort.perm ..
  have hr : Frame D Empty m t := by
    intro j hj
    have := D.limit
    apply hf
    · by_contra hb
      exact hj (.inr (.inr (.inl (by omega))))
    · by_contra hb
      exact hj (.inr (.inr (.inr (.inl (by omega)))))
  have hw : Stored D f t := by
    intro i hi
    have hb := D.pos_lt hi
    rw [hf _ (by omega) (by omega),he _ hb]
    exact congrArg f (List.getElem_idxOf hb)
  by_cases hx : D.xs = []
  · refine ⟨t,[],ht,hr,hw,?_,by rw [hx],List.Pairwise.nil⟩
    exact fun j hj => by simp at hj
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil D.xs hx
  let g (j : ℕ) := D.xs[j]?.getD i
  have hg (j) (hj : j < D.xs.length) : g j = D.xs[j] := by
    simp [g,List.getElem?_eq_getElem hj]
  have hs : (List.range D.xs.length).map g = D.xs := by
    refine List.ext_getElem (by simp) ?_
    intro j hj hj'
    rw [List.getElem_map,List.getElem_range,hg _ hj']
  have hz : (as.map g).map D.pos = as := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro j hj
    have hj' := List.mem_range.mp (hp.mem_iff.mp hj)
    exact (congrArg D.pos (hg j hj')).trans (D.nodup.idxOf_getElem j hj')
  refine ⟨t,as.map g,ht,hr,hw,by rw [InOrder,hz];exact ho,hs ▸ hp.map g,?_⟩
  rw [List.pairwise_map]
  apply (VectorSort.stable hk).imp_of_mem
  intro j k hj hl hle
  have hj' := List.mem_range.mp (hp.mem_iff.mp hj)
  have hk' := List.mem_range.mp (hp.mem_iff.mp hl)
  simp only [VectorSort.Before,F,he _ hj',he _ hk'] at hle
  simpa only [By,hg j hj',hg k hk',Data.pos,D.nodup.idxOf_getElem] using hle

def boundTerm :=
  (reg 9 + E.lit 1)*reg 10 + (reg 8 + E.lit 1)*(reg 8 + E.lit 1) + reg 10 + reg 8 + E.lit 1

def byKey (c : Cmd) := scan 16 (reg 13) c ▷ set (.lit 97) (reg 13) ▷
  set (.lit 98) boundTerm ▷ VectorSort.sort

def sortCost (k cap : ℕ) := 1+(k*5+1)+(1+(1+VectorSort.cost k cap))

theorem byKey_spec (h : Input D m) (hh : ∀ i ∈ D.xs, f i ≤ D.cap)
    (step : ∀ t, Frame D Empty m t → ∀ j (hj : j < D.xs.length), t 16 = j →
      Runs B I c t (write t (D.a+j) (f D.xs[j])) 3) :
    ∃ t ys, Runs B I (byKey c) m t (sortCost D.xs.length D.cap) ∧
      Frame D Empty m t ∧ Stored D f t ∧ InOrder D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (By D f) := by
  have ha := D.space
  have hn := D.limit
  let R (j : ℕ) (u : Mem) := Frame D Empty m u ∧ u 16 = j ∧
    ∀ i (hi : i < D.xs.length), i < j → u (D.a+i) = f D.xs[i]
  have hi : R 0 (write m 16 0) :=
    ⟨(Frame.refl D Empty m).low _ (by decide),write_eq ..,fun _ _ h => by omega⟩
  have step' (j) (hj : j < D.xs.length) (u : Mem) (hu : R j u) :
      ∃ v, Runs B I c u v 3 ∧ v 16 = j ∧ R (j+1) (write v 16 (j+1)) := by
    refine ⟨_,step u hu.1 j hj hu.2.1,(write_ne (by omega) _ _).trans hu.2.1,
      (hu.1.write _ (.inr (.inr (.inr (.inl (by omega)))))).low _ (by decide),write_eq ..,?_⟩
    intro i hi hij
    rw [write_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hh|rfl
    · rw [write_ne (by omega),hu.2.2 i hi hh]
    · rw [write_eq]
  obtain ⟨u,hu,hu',_,he⟩ := scanning (i := 16) (b := reg 13) R
    (fun _ _ _ hg => ⟨hg.2.1,register (h.safe hg.1).count⟩) D.len step' hi
  have hu₁ := (register (B := B) (I := I) (h.safe hu').count).assign 97 D.len
  have hv := hu'.write D.xs.length (i := 97) (.inr (.inr (.inl (by decide))))
  have g := h.safe hv
  have hs := (register (B := B) (I := I) g.units).add (lit 1)
  have hk : Term B I (write u 97 D.xs.length) boundTerm D.cap :=
    ((((((register g.horizon).add (lit 1)).mul (register g.tags)).add
      (hs.mul hs)).add (register g.tags)).add (register g.units)).add (lit 1)
  have hu₂ := hk.assign 98 D.bound
  have hw := hv.write D.cap (i := 98) (.inr (.inr (.inl (by decide))))
  obtain ⟨t,ys,ht,hf,hsr,ho,hp,hs⟩ := decode (h.safe hw) hh
    (fun j hj => by rw [write_ne (by omega),write_ne (by omega),he j hj hj]) I
    ((write_ne (by decide) _ _).trans (write_eq ..)) (write_eq ..)
  exact ⟨t,ys,hu.seq (hu₁.seq (hu₂.seq ht)),hw.trans hf,hsr,ho,hp,hs⟩

end DSA.RAM.Grouping.Cohort
