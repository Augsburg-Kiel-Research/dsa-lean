/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueColor

@[expose] public section

/-!
# The queue instance for a single height

A real record has a matching supplier in its cohort. A virtual record
takes its lifetime from a window fully covered by its supplier. All
virtual records at one depth form a single queue because their windows
are equal or disjoint. The key is (depth, block, bucket, bin). Block
zero is reserved for the virtual queue.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Finset

abbrev Tag := ℕ × ℕ × Key
abbrev Out := Item × Item × Tag
abbrev owner (o : Out) := o.1
abbrev job (o : Out) := o.2.1
abbrev key (o : Out) := o.2.2

structure Good (P : Plan) (xs : Chain) : Prop where
  pos : 0 < P.1
  sound : Sound xs
  positive : Positive xs
  tagged : Tagged xs
  nodup : xs.Nodup
  cap : Cap xs P.2
  same : Same xs

structure Origin (xs : Chain) (o : Out) : Prop where
  from_list : owner o ∈ xs
  valid : start (job o) < stop (job o)
  height : size (job o) = size (owner o)
  supply : Includes (owner o) (job o)
  clock : ∃ i ∈ xs, start i = start (job o)

structure Small (P : Plan) (n : ℕ) (o : Out) : Prop where
  level : (key o).1 < n
  bucket : (key o).2.1 ≤ blocks P
  rank : (key o).2.2.1 ≤ P.2.log2
  bin : (key o).2.2.2 < 2*denom P

def Aligned (o v : Out) :=
  key o = key v → start (job o) < start (job v) → stop (job o) ≤ stop (job v)

def Separate (o v : Out) :=
  Touch (job o) (job v) → owner o = owner v → o = v

structure Catalog (P : Plan) (xs : Chain) (n : ℕ) (os : List Out) : Prop where
  origin : ∀ o ∈ os, Origin xs o
  bound : ∀ o ∈ os, Small P n o
  align : ∀ o ∈ os, ∀ v ∈ os, Aligned o v
  unique : ∀ o ∈ os, ∀ v ∈ os, Separate o v

def cohort (P : Plan) (xs : Chain) (i : Item) := group P xs (cell P xs i)
def subsetLinks (P : Plan) (xs : Chain) (i : Item) := links (cohort P xs i) (denom P)
def omission (P : Plan) (xs : Chain) (i : Item) := lost (cohort P xs i) (denom P)

def real (P : Plan) (xs : Chain) (n : ℕ) (i : Item) (e : Link) : Out :=
  (source e,enlarged (subsetLinks P xs i) e,n,block P (cell P xs i)+1,e.1)

def copy (a i : Item) : Item := ((start a,stop a,size i),i.2)

def replica (n : ℕ) (a i : Item) : Out := (i,copy a i,n,0,0,0)

def ordinary (P : Plan) (xs : Chain) (n : ℕ) :=
  (short P xs).flatMap fun i => (subsetLinks P xs i).map (real P xs n i)

def full (a i : Item) := decide (start i ≤ start a ∧ stop a ≤ stop i)

def copies (P : Plan) (xs : Chain) (n : ℕ) :=
  (next P xs).flatMap fun i =>
    let a := window P xs i
    ((lengthy P xs).filter (full a)).map (replica n a)

def level (P : Plan) (xs : Chain) (n : ℕ) := ordinary P xs n ++ copies P xs n

variable {P : Plan} {xs ys : Chain} {i j : Item} {n : ℕ} {e f : Link} {o v : Out}

theorem Good.sub (h : Good P xs) (hs : ys.Sublist xs) : Good P ys :=
  ⟨h.pos,h.sound.sub hs.subset,h.positive.sub hs.subset,h.tagged.sub hs.subset,
    h.nodup.sublist hs,h.cap.sub hs.subset,fun i hi j hj => h.same i (hs.subset hi) j (hs.subset hj)⟩

theorem Origin.sub (h : Origin ys o) (hs : ys ⊆ xs) : Origin xs o := by
  obtain ⟨i,hi,he⟩ := h.clock
  exact ⟨hs h.from_list,h.valid,h.height,h.supply,_,hs hi,he⟩

theorem Origin.touch (a : Origin xs o) (b : Origin ys v) (ht : Touch (job o) (job v)) :
    Touch (owner o) (owner v) :=
  ⟨a.supply.1.trans_lt (ht.1.trans_le b.supply.2),
    b.supply.1.trans_lt (ht.2.trans_le a.supply.2)⟩

theorem cohort_mem (hi : i ∈ short P xs) : i ∈ cohort P xs i :=
  mem_group.mpr ⟨hi,rfl⟩

theorem cohort_eq (he : cell P xs i = cell P xs j) : cohort P xs i = cohort P xs j :=
  congrArg (group P xs) he

theorem Good.cover (h : Good P xs) (i : Item) :
    Cover (cohort P xs i) (denom P) (subsetLinks P xs i) (omission P xs i) :=
  Queue.cover (h.nodup.sublist (group_sub _ _ _)) (denom_pos h.pos)

theorem Good.omitted (h : Good P xs) (i : Item) :
    (omission P xs i).length ≤ quota P := by
  apply (Nat.le_div_iff_mul_le (denom_pos h.pos)).mpr
  rw [mul_comm]
  exact (h.cover i).loss.trans (group_size h.sound h.nodup h.cap _ _)

theorem origin_start {ys : Chain} {Q : ℕ} {es : List Link}
    (h : Cover xs Q es ys) (he : e ∈ es) :
    ∃ i ∈ xs, start i = start (enlarged es e) := by
  rcases max_mem ((es.filter (Queue.prior e)).map fun j => start (source j))
      (start (source e)) with h₀ | h₁
  · exact ⟨_,h.source_mem he,h₀.symm⟩
  obtain ⟨j,hj,hj'⟩ := List.mem_map.mp h₁
  exact ⟨_,h.source_mem (List.mem_filter.mp hj).1,hj'⟩

theorem Good.real_origin (h : Good P xs) (he : e ∈ subsetLinks P xs i) :
    Origin xs (real P xs n i e) := by
  have hc := h.cover i
  have hg := h.sub (group_sub P xs (cell P xs i))
  have hs := hc.encloses _ he
  refine Origin.sub (ys := cohort P xs i) ?_ (group_sub P xs _).subset
  exact ⟨hc.source_mem he,hs.1.trans_lt ((hg.sound _ (hc.target_mem he)).trans_le hs.2),
    hc.height hg.same he,hc.supplied _ he,origin_start hc he⟩

theorem Good.real_small (h : Good P xs) (he : e ∈ subsetLinks P xs i) :
    Small P (n+1) (real P xs n i e) := by
  obtain ⟨ha,hb⟩ := (h.cover i).keys _ he
  exact ⟨Nat.lt_succ_self _,block_lt _ _,
    ha.trans (log_mono (group_size h.sound h.nodup h.cap _ _)),hb⟩

theorem Good.virt_origin (h : Good P xs) (hi : i ∈ next P xs) (hj : j ∈ lengthy P xs)
    (hf : Includes j (window P xs i)) : Origin xs (replica n (window P xs i) j) :=
  ⟨(lengthy_sub _ _).subset hj,win_valid h.sound hi,rfl,hf,win_start hi⟩

theorem Good.virt_small (h : Good P xs) (a j : Item) : Small P (n+1) (replica n a j) :=
  ⟨Nat.lt_succ_self _,Nat.zero_le _,Nat.zero_le _,Nat.mul_pos (by decide) (denom_pos h.pos)⟩

theorem mem_ordinary :
    o ∈ ordinary P xs n ↔ ∃ i ∈ short P xs, ∃ e ∈ subsetLinks P xs i, real P xs n i e = o := by
  simp [ordinary]

theorem mem_copies :
    o ∈ copies P xs n ↔ ∃ i ∈ next P xs, ∃ j ∈ lengthy P xs,
      Includes j (window P xs i) ∧ replica n (window P xs i) j = o := by
  simp only [copies,List.mem_flatMap,List.mem_map,List.mem_filter,full,decide_eq_true_iff]
  simp only [Includes,start,stop,and_assoc]

end DSA.Queue.Layer
