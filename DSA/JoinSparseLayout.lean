/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSparsePass

@[expose] public section

/-!
# Two sparse passes and reconstruction

All computations here work on rows tagged by arbitrary distinct
natural numbers, so the very same tape algorithm can be used after
collapsing outside requests into boxes.
-/

namespace DSA.Join.Pivot.Sparse
open Machine Finset
open Machine.Boxing (Item item)
open scoped Classical

def along (t : ℚ) (r : Bool) (i : Item) :=
  if r then decide (t < i.1.1) else decide (i.1.2.1 ≤ t)

def key (r : Bool) (i : Item) := if r then i.1.1 else -i.1.2.1

def schedule (t : ℚ) (r : Bool) (xs : List Item) :=
  (xs.filter (along t r)).mergeSort fun i j => decide (key r i ≤ key r j)

def run (qs : List ℚ) (a : Table) (xs : List Item) := xs.foldl (place qs) a

def pass (g : Grid) (t H : ℚ) (r : Bool) (a : Table) (xs : List Item) :=
  run (options g xs.length H a) a (schedule t r xs)

def read (a : Table) (i : Item) :=
  (((a.filter fun e => decide (e.1 = i)).map Prod.snd).headD 0)

def output (t : ℚ) (a b : Table) (i : Item) :=
  if t < i.1.1 then read b i else read a i

def plan (g g' : Grid) (t H : ℚ) (a : Table) (xs : List Item) :=
  xs.map (output t (pass g t H false a xs) (pass g' t H true a xs))

variable {ι : Type} [Fintype ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {t H : ℚ} {r : Bool} {y : ι → ℚ} {g g' : Grid} {cs a : Table} {S : Finset ι}
    {xs : List ι}

omit [Fintype ι] in
theorem read_spec (h : Stored X tag S y a) {i : ι} (hi : i ∈ S) :
    read a (item X tag i) = y i := by
  let ys := ((a.filter fun e => decide (e.1 = item X tag i)).map Prod.snd)
  have hm : y i ∈ ys := List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨(h _).mpr ⟨i,hi,rfl⟩,decide_eq_true rfl⟩,rfl⟩
  obtain ⟨p,hp,hr⟩ := List.mem_map.mp (head_mem hm 0)
  obtain ⟨hp,he⟩ := List.mem_filter.mp hp
  obtain ⟨j,hj,rfl⟩ := (h _).mp hp
  have hh : j = i := tag.injective (congrArg Prod.snd (of_decide_eq_true he))
  subst j
  exact hr.symm

def Complete (xs : List ι) := xs.Nodup ∧ ∀ i, i ∈ xs

theorem Complete.length (h : Complete xs) : xs.length = Fintype.card ι := by
  rw [← List.toFinset_card_of_nodup h.1,show xs.toFinset = univ by ext; simp [h.2],card_univ]

structure Support (X : Instance ι) (t H : ℚ) (y : ι → ℚ) (r : Bool) (g : Grid) : Prop where
  positive : 0 < g.1
  shift : 0 ≤ g.2.2
  uniform : ∀ i ∈ side X t r, X.height i = g.1
  available : ∃ A : Palette X t H y r, A.base = floorAt g

theorem pass_spec (h : Support X t H y r g) (hs : Stored X tag (X.live t) y cs)
    (hx : Complete xs) :
    ∃ z, Stored X tag (X.live t ∪ side X t r) z
      (pass g t H r cs (xs.map (item X tag))) ∧ Extension X t H y r z ∧
        ∀ i ∈ X.live t, z i = y i := by
  let l := xs.filter (along t r ∘ item X tag)
  let f := fun i j => decide (priority X r i ≤ priority X r j)
  have he : (l.mergeSort f).map (item X tag) = schedule t r (xs.map (item X tag)) := by
    rw [schedule,List.filter_map]
    exact List.map_mergeSort (fun _ _ _ _ => rfl)
  have hh : (l.mergeSort f).Pairwise (fun i j => priority X r i ≤ priority X r j) := by
    refine List.Pairwise.imp (R := fun i j => f i j = true)
      (fun {_ _} h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ l)
    · intro a b c h g
      exact decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true g))
    · intro a b
      simp [f,le_total]
  have hn := (List.mergeSort_perm l f).nodup_iff.mpr (hx.1.filter _)
  have hm : (l.mergeSort f).toFinset = side X t r := by
    ext i
    cases r <;> simp [l,hx.2,side,along,item] <;> exact decide_eq_true_iff
  obtain ⟨A,ha⟩ := h.available
  have hu := fold_sound A ha h.positive h.shift h.uniform hs _ hh hn
    (fun i hi => hm ▸ List.mem_toFinset.mpr hi)
  rw [hm,he] at hu
  rw [pass,List.length_map,hx.length,run]
  obtain ⟨z,hz,hz'⟩ := done hu h.positive h.shift
  refine ⟨z,hz,hz',?_⟩
  obtain ⟨_,u,_,hu,hy,_⟩ := hu
  intro i hi
  rw [← read_spec hz (mem_union_left _ hi),read_spec hu (mem_union_left _ hi),hy _ hi]

theorem plan_spec (hl : Support X t H y false g) (hr : Support X t H y true g')
    (hs : Stored X tag (X.live t) y cs) (hy : Stack X t H y) (hx : Complete xs) :
    ∃ z : ι → ℚ, plan g g' t H cs (xs.map (item X tag)) = xs.map z ∧
      X.Fits (fun i => (z i : ℝ)) H := by
  obtain ⟨l,ha,hz,hc⟩ := pass_spec hl hs hx
  obtain ⟨u,hb,hu,_⟩ := pass_spec hr hs hx
  refine ⟨_,?_,combine_fit hy hz hu⟩
  rw [plan,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,output,show (item X tag i).1.1 = X.start i from rfl]
  rcases split X t i with hi|hi|hi
  · rw [ite_eq_right (X.mem_live.mp hi).1.not_gt,ite_eq_left hi,
      read_spec ha (mem_union_left _ hi),hc _ hi]
  · have hn := (X.valid i).le.trans (left.mp hi)
    rw [ite_eq_right hn.not_gt,ite_eq_right (outside hi),ite_eq_left hi,
      read_spec ha (mem_union_right _ hi)]
  · have hn : i ∉ side X t false := fun h => opposite h hi ⟨X.valid _,X.valid _⟩
    rw [ite_eq_left (right.mp hi),ite_eq_right (outside hi),ite_eq_right hn,
      read_spec hb (mem_union_right _ hi)]

end DSA.Join.Pivot.Sparse
