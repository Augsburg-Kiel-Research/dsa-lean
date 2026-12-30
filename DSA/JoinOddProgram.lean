/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinWeaveOrder
public import DSA.JoinPivotTape

@[expose] public section

/-!
# Binary representation of the odd-order construction

A dummy is a missing item of height one. Prefix sums up to a
specified label compute all central positions. The left grid
uses the height of the even prefix as its threshold.
-/

namespace DSA.Join.Matchings.Code
open Finset Pivot Pivot.Sparse Machine
open Machine.Boxing (Item item)
open scoped Classical

abbrev Vertex := Option Item

def evenItem (i : Item) := decide (⌊i.1.2.2⌋₊ % 2 = 0)

def frontList (xs : List Item) := (xs.filter evenItem).map some

def oddList (xs : List Item) := xs.filter (fun i => !(evenItem i))

def route (xs : List Item) :=
  let v := oddList xs
  vertices (weave (ordered (fun i => -i.1.1) v) (ordered (fun i => i.1.2.1) v))

def pile (xs : List Item) := frontList xs ++ none :: (route xs ++ [none])

def dimItem (i : Vertex) : ℚ := (i.getD ((0,0,1),0)).1.2.2

def total (xs : List Vertex) := (xs.map dimItem).sum

def address (xs : List Vertex) (i : Item) := total (xs.take (xs.idxOf (some i)))

def build (xs : List Item) := xs.map fun i => (i,address (pile xs) i)

def arrays (t L : ℚ) (xs : List Item) :=
  let s := xs.filter (active t)
  let E := total (frontList s)
  plan (grid E false) (grid E true) t (L+3) (build s) xs

def program (p : ℚ × List Row) := arrays p.1 (peak p.2) p.2.zipIdx

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {t : ℚ} {d : ι → ℕ} {tag : ι ↪ ℕ}

def embed (X : Instance ι) (tag : ι ↪ ℕ) : Option ι ↪ Vertex where
  toFun := Option.map (item X tag)
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp [item] at h ⊢
    exact h.2

omit [Fintype ι] [DecidableEq ι] in
theorem dimItem_eq (hd : X.Integral d) (i : Option ι) :
    dimItem (embed X tag i) = (dim d i : ℚ) := by
  cases i with
  | none => simp [dim,dimItem,embed]
  | some i => exact hd i

omit [Fintype ι] [DecidableEq ι] in
theorem total_map (hd : X.Integral d) (xs : List (Option ι)) :
    total (xs.map (embed X tag)) = size (dim d) xs := by
  induction xs with
  | nil => simp [total,size]
  | cons i xs ih =>
    rw [List.map_cons,size_cons,Nat.cast_add,← ih]
    simp [total,dimItem_eq hd]

omit [Fintype ι] [DecidableEq ι] in
theorem address_map (hd : X.Integral d) (xs : List (Option ι)) (i : ι) :
    address (xs.map (embed X tag)) (item X tag i) = pos (dim d) (some i) xs := by
  have he : some (item X tag i) = embed X tag (some i) := rfl
  have hm : (xs.map (embed X tag)).idxOf (embed X tag (some i)) = xs.idxOf (some i) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.map_cons,List.idxOf_cons,List.idxOf_cons]
      simp [ih]
  rw [address,he,hm,← List.map_take,total_map hd]
  clear hm
  suffices hh : size (dim d) (xs.take (xs.idxOf (some i))) = pos (dim d) (some i) xs from
    congrArg Nat.cast hh
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [pos,List.idxOf_cons]
    by_cases hj : some i = j
    · subst j; simp [size]
    · simp [hj,Ne.symm hj,ih]

omit [Fintype ι] [DecidableEq ι] in
theorem even_eq (hd : X.Integral d) :
    evenItem ∘ item X tag = even d := by
  funext i
  change decide (⌊X.height i⌋₊ % 2 = 0) = _
  rw [hd,Nat.floor_natCast]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem front_map (hd : X.Integral d) (xs : List ι) :
    frontList (xs.map (item X tag)) = (front d xs).map (embed X tag) := by
  rw [frontList,List.filter_map,even_eq hd,List.map_map,front,List.map_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem ordered_map (f : Item → ℚ) (xs : List ι) :
    ordered f (xs.map (item X tag)) =
      (ordered (f ∘ item X tag) xs).map (embed X tag) := by
  have he : sorted f (xs.map (item X tag)) =
      (sorted (f ∘ item X tag) xs).map (item X tag) :=
    by symm; exact List.map_mergeSort (fun _ _ _ _ => rfl)
  rw [ordered,he,ordered,List.map_append,List.map_replicate,List.length_map,List.map_map,List.map_map]
  rfl

omit [Fintype ι] in
theorem route_map (hd : X.Integral d) (xs : List ι) :
    route (xs.map (item X tag)) = (vertices (marriage X d xs)).map (embed X tag) := by
  have he : oddList (xs.map (item X tag)) = (tail d xs).map (item X tag) := by
    rw [oddList,List.filter_map,tail]
    have hh := even_eq (tag := tag) hd
    rw [← hh]
    rfl
  dsimp only [route]
  rw [he,ordered_map,ordered_map,weave_map]
  rfl

theorem pile_map (hd : X.Integral d) (xs : List ι) (hx : xs.Perm (X.live t).toList) :
    pile (xs.map (item X tag)) = ((order X t d xs hx).seq true).map (embed X tag) := by
  rw [pile,front_map hd,route_map hd,Order.seq,List.map_append,List.map_cons,List.map_append]
  rfl

theorem build_spec (hd : X.Integral d) (xs : List ι) (hx : xs.Perm (X.live t).toList) :
    Stored X tag (X.live t) (order X t d xs hx).bottom (build (xs.map (item X tag))) := by
  rw [build,pile_map hd xs hx,List.map_map]
  intro p
  simp only [List.mem_map,Function.comp_apply,address_map hd,Order.bottom,Order.index]
  simp only [hx.mem_iff,mem_toList,eq_comm]

theorem arrays_spec (hd : X.Integral d) (hs : ∀ i, ¬X.Active i t → X.height i = 2)
    {xs : List ι} (hx : Complete xs) :
    ∃ z : ι → ℚ, arrays t X.peak (xs.map (item X tag)) = xs.map z ∧
      X.Fits (fun i => (z i : ℝ)) ((X.peak+3:ℚ):ℝ) := by
  let ys := xs.filter (active t ∘ item X tag)
  have hy : ys.Perm (X.live t).toList := by
    apply (List.perm_ext_iff_of_nodup (hx.1.filter _) (nodup_toList _)).mpr
    intro i
    rw [List.mem_filter,mem_toList,X.mem_live]
    simp only [hx.2,true_and,Function.comp_apply,active,item,Instance.Active,Bool.and_eq_true]
    exact and_congr decide_eq_true_iff decide_eq_true_iff
  let A := order X t d ys hy
  have hh (r : Bool) (i) (hi : i ∈ side X t r) : X.height i = 2 :=
    hs _ (fun h => outside hi (X.mem_live.mpr h))
  dsimp only [arrays]
  rw [List.filter_map,front_map hd,total_map hd]
  exact plan_spec (support A hd false (hh false)) (support A hd true (hh true))
    (build_spec hd ys hy) (A.stack hd) hx

theorem program_spec {n : ℕ} {X : Instance (Fin n)} {d : Fin n → ℕ}
    (hd : X.Integral d) (hs : ∀ i, ¬X.Active i t → X.height i = 2) :
    packed X (X.peak+3) (program (t,Machine.rows X)) := by
  obtain ⟨z,hz,hf⟩ := arrays_spec (tag := Naming.label) hd hs (full n)
  refine ⟨z,?_,hf⟩
  simp only [program,peak_eq,input_items]
  rw [hz,List.finRange,List.map_ofFn]
  rfl

end DSA.Join.Matchings.Code
