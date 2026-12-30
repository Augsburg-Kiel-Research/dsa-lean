/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxState

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}


def key (D : Data ι B) (m : Mem) (b : ι) := D.r b * (D.h+1) + m (loc 3 (D.tag b))

theorem key_upper (h : Input D m) (hi : i < D.xs.length) :
    key D m D.xs[i] ≤ U D.R D.h := by
  have hh := Nat.mul_le_mul_right (D.h+1) (D.legal hi)
  have := h.beginning D.xs[i]
  unfold key U
  rw [Nat.add_mul,one_mul]
  omega

theorem key_earlier (h : Input D m) (he : key D m b ≤ key D m c) :
    Earlier D.X D.r b c := by
  rcases lt_trichotomy (D.r b) (D.r c) with hh|hh|hh
  · exact .inl hh
  · refine .inr ⟨hh,((h.start b).le (h.start c) D.unit).mp ?_⟩
    rw [key,key,hh] at he;omega
  · have hb := Nat.mul_le_mul_right (D.h+1) (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at hb
    have := h.beginning c
    unfold key at he
    omega

def slot (e : E) := E.get (reg 96 + reg 54 + e)
def putKey := set (reg 96 + reg 11)
  (Cohort.row 28 (reg 11) * (reg 9 + E.lit 1) + Cohort.row 3 (Cohort.row 27 (reg 11)))

def sort := scan 11 (reg 54) putKey ▷ set (.lit 97) (reg 54) ▷
  set (.lit 98) (reg 52 * (reg 9 + E.lit 1)) ▷ VectorSort.sort

def sortCost (k R h : ℕ) := 1+(k*3+1)+(1+(1+VectorSort.cost k (U R h)))

def Sorted (D : Data ι B) (m : Mem) (ys : List ι) :=
  ∀ i (hi : i < ys.length), ∃ j, ∃ hj : j < D.xs.length,
    m (D.a+D.xs.length+i) = j ∧ ys[i] = D.xs[j]

theorem Sorted.write (h : Sorted D m ys) (hi : i < D.a) (v : ℕ) :
    Sorted D (Exact.write m i v) ys := by
  intro j hj
  obtain ⟨k,hk,hg,he⟩ := h j hj
  exact ⟨_,hk,(write_ne (by omega) _ _).trans hg,he⟩

theorem sort_done (I : Words) (h : Input D m) (hu : Input D u)
    (he : ∀ i (hi : i < D.xs.length), u (D.a+i) = key D m D.xs[i])
    (hn : u 97 = D.xs.length) (hb : u 98 = U D.R D.h) :
    ∃ t ys, Runs B I VectorSort.sort u t (VectorSort.cost D.xs.length (U D.R D.h)) ∧
      SortFrame D u t ∧ Sorted D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (Earlier D.X D.r) := by
  let f (i : ℕ) := u (D.a+i)
  have hk (i) (hi : i < D.xs.length) : f i ≤ U D.R D.h :=
    (he i hi).le.trans (key_upper h hi)
  have ha := D.low_addr
  obtain ⟨t,as',ht,hp,ho,hr,hf⟩ := VectorSort.spec I D.count D.bound hu.base hn hb
    (by omega) (fun _ _ => rfl) hk
  have hg : SortFrame D u t := by
    intro j hj
    have := D.len
    have := D.fits
    apply hf
    · by_contra hb
      exact hj (.inr (.inl (by omega)))
    · by_contra hb
      exact hj (.inr (.inr (.inl (by omega))))
  by_cases hx : D.xs = []
  · exact ⟨t,[],ht,hg,by simp [Sorted],by rw [hx],List.Pairwise.nil⟩
  obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil D.xs hx
  let g (j : ℕ) := D.xs[j]?.getD a
  have hg' (j) (hj : j < D.xs.length) : g j = D.xs[j] := by
    simp [g,List.getElem?_eq_getElem hj]
  have hs : (List.range D.xs.length).map g = D.xs := by
    refine List.ext_getElem (by simp) ?_
    intro j hj hj'
    rw [List.getElem_map,List.getElem_range,hg' _ hj']
  have hx' (j) (hj : j ∈ as') := List.mem_range.mp (hp.mem_iff.mp hj)
  refine ⟨t,as'.map g,ht,hg,?_,hs ▸ hp.map g,?_⟩
  · intro j hj
    have hj' : j < as'.length := by simpa using hj
    refine ⟨_,hx' _ (List.getElem_mem hj'),hr _ hj',?_⟩
    rw [List.getElem_map,hg' _ (hx' _ (List.getElem_mem hj'))]
  · rw [List.pairwise_map]
    apply ho.imp_of_mem
    intro j k hj hl hle
    rw [hg' _ (hx' _ hj),hg' _ (hx' _ hl)]
    apply key_earlier h
    rw [← he _ (hx' _ hj),← he _ (hx' _ hl)]
    exact hle


theorem sort_run (I : Words) (h : Input D m) :
    ∃ t ys, Runs B I sort m t (sortCost D.xs.length D.R D.h) ∧
      SortFrame D m t ∧ Sorted D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (Earlier D.X D.r) := by
  have ha := D.low_addr
  have hn := D.len
  have hb := D.fits
  let R (j : ℕ) (u : Mem) := SortFrame D m u ∧ u 11 = j ∧
    ∀ i (hi : i < D.xs.length), i < j → u (D.a+i) = key D m D.xs[i]
  have hi : R 0 (write m 11 0) :=
    ⟨SortFrame.tick (D := D) (Area.refl _ _) _,write_eq ..,fun _ _ h => by omega⟩
  have step (j) (hj : j < D.xs.length) (u : Mem) (hu : R j u) :
      ∃ v, Runs B I putKey u v 1 ∧ v 11 = j ∧ R (j+1) (write v 11 (j+1)) := by
    have hu' := h.keep hu.1
    have he := (at_loc (B:=B) (I:=I) (register hu.2.1) 27).get (hu'.labels _ hj)
    have hh := (at_loc (B:=B) (I:=I) (register hu.2.1) 28).get (hu'.values _ hj)
    have hs := (at_loc he 3).get (hu.1.main _ (work.col D (by decide) (by decide) (D.tags D.xs[j])))
    have hk := ((hh.mul ((register hu'.horizon).add (lit 1))).add hs)
    have hr := ((register hu'.base).add (register hu.2.1)).save hk
      ((key_upper h hj).trans D.bound)
    refine ⟨_,hr,(write_ne (by omega) _ _).trans hu.2.1,SortFrame.tick (D:=D)
      (Area.set hu.1 _ (.inr (.inr (.inl (by omega))))) _,write_eq ..,?_⟩
    intro i hi hij
    rw [write_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hh|rfl
    · rw [write_ne (by omega),hu.2.2 i hi hh]
    · rw [write_eq];rfl
  obtain ⟨u,hu,hu',_,he⟩ := scanning (i := 11) (b := reg 54) R
    (fun _ _ _ hg => ⟨hg.2.1,register (h.keep hg.1).length⟩) D.count step hi
  have hu₁ := (register (B:=B) (I:=I) (h.keep hu').length).assign 97 D.count
  have hv : SortFrame D m (write u 97 D.xs.length) := Area.set hu' _ (.inr (.inl (by decide)))
  have g := h.keep hv
  have hu₂ := ((register (B:=B) (I:=I) g.rows).mul ((register g.horizon).add (lit 1))).assign
    98 D.bound
  have hw : SortFrame D m (write (write u 97 D.xs.length) 98 (U D.R D.h)) :=
    Area.set hv _ (.inr (.inl (by decide)))
  obtain ⟨t,ys,ht,hf,ho,hp,hs⟩ := sort_done I h (h.keep hw)
    (fun j hj => by rw [write_ne (by omega),write_ne (by omega),he j hj hj])
    ((write_ne (by decide) _ _).trans (write_eq ..)) (write_eq ..)
  exact ⟨t,ys,hu.seq (hu₁.seq (hu₂.seq ht)),Area.trans hw hf,ho,hp,hs⟩


end DSA.RAM.Grouping.AuxCatalogue
