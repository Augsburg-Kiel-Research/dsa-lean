/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueResolve
public import DSA.Peak

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! Run the depth-limited pass separately on each height class.
The second component of the plan is binary. It never needs to be
expanded into a list of seats. -/

abbrev Task := ℕ × List Row
def data (q : Task) := q.2.zipIdx
def classes (q : Task) := ((data q).map size).dedup
def steps (q : Task) := 64 * (classes q).length * q.1
def plan (q : Task) (a : ℚ) : Plan := (steps q,⌊peak q.2 / a⌋₊)
def slice (q : Task) (a : ℚ) := (data q).filter fun i => decide (size i = a)
def emit (q : Task) (a : ℚ) := listOut (plan q a) (steps q) (slice q a)
instance outDecEq : DecidableEq Out :=
  letI : DecidableEq Tag := inferInstance
  letI : DecidableEq (Item × Tag) := inferInstance
  inferInstanceAs (DecidableEq (Item × Item × Tag))

def build (q : Task) := ((classes q).flatMap (emit q)).dedup
def pick (q : Task) (i : Item) :=
  resolve (plan q (size i)) (steps q) (slice q (size i)) i
def cost (q : Task) (a : ℚ) := (capacity (plan q a) (steps q) : ℚ) * a
def total (q : Task) := ((classes q).map (cost q)).sum
def preceding (q : Task) (a : ℚ) :=
  (((classes q).filter fun b => decide (b < a)).map (cost q)).sum

variable {n d : ℕ} (X : Instance (Fin n)) {q : Task} {a : ℚ} {i : Item} {o : Out}
abbrev task (X : Instance (Fin n)) (d : ℕ) : Task := (d,rows X)
abbrev raw (u : Fin n) : Item := item X Fin.valEmbedding u

theorem data_eq (d : ℕ) : data (task X d) = (List.finRange n).map (raw X) := by
  apply List.ext_getElem (by simp [data,rows])
  intro u hu hv
  simp [data,raw,item,rows]

theorem mem_data : i ∈ data (task X d) ↔ ∃ u, raw X u = i := by
  rw [data_eq]
  simp

theorem raw_mem (u : Fin n) : raw X u ∈ data (task X d) := (mem_data X).mpr ⟨_,rfl⟩

theorem raw_inj : Function.Injective (raw X) :=
  fun _ _ h => Fin.ext (congrArg Prod.snd h)

theorem data_tagged (d : ℕ) : Tagged (data (task X d)) := by
  intro i hi j hj ht
  obtain ⟨u,rfl⟩ := (mem_data X).mp hi
  obtain ⟨v,rfl⟩ := (mem_data X).mp hj
  exact congrArg (raw X) (Fin.ext ht)

theorem data_valid (d : ℕ) : Sound (data (task X d)) := by
  intro i hi
  obtain ⟨u,rfl⟩ := (mem_data X).mp hi
  exact X.valid _

theorem data_pos (d : ℕ) : Positive (data (task X d)) := by
  intro i hi
  obtain ⟨u,rfl⟩ := (mem_data X).mp hi
  exact X.pos _

theorem classes_nodup (q : Task) : (classes q).Nodup := List.nodup_dedup _

theorem class_mem (hi : i ∈ data q) : size i ∈ classes q :=
  List.mem_dedup.mpr (List.mem_map_of_mem hi)

theorem classes_eq (d : ℕ) : (classes (task X d)).toFinset = univ.image X.height := by
  ext a
  simp only [classes,List.mem_toFinset,List.mem_dedup,List.mem_map,mem_data X,mem_image,mem_univ]
  constructor
  · rintro ⟨i,⟨u,rfl⟩,rfl⟩
    exact ⟨u,trivial,rfl⟩
  rintro ⟨u,_,rfl⟩
  exact ⟨_,⟨u,rfl⟩,rfl⟩

theorem classes_length (d : ℕ) :
    (classes (task X d)).length = (univ.image X.height).card := by
  rw [← classes_eq X d,List.toFinset_card_of_nodup (classes_nodup _)]

theorem classes_pos [Nonempty (Fin n)] (d : ℕ) : 0 < (classes (task X d)).length := by
  rw [classes_length]
  exact card_pos.mpr (univ_nonempty.image _)

theorem steps_pos [Nonempty (Fin n)] (hd : 0 < d) : 0 < steps (task X d) :=
  Nat.mul_pos (Nat.mul_pos (by decide) (classes_pos X _)) hd

theorem class_pos (ha : a ∈ classes (task X d)) : 0 < a := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
  exact data_pos X _ _ hi

@[simp] theorem mem_slice : i ∈ slice q a ↔ i ∈ data q ∧ size i = a := by simp [slice]

theorem slice_sub (q : Task) (a : ℚ) : (slice q a).Sublist (data q) := List.filter_sublist

theorem slice_cap (ha : a ∈ classes (task X d)) :
    Cap (slice (task X d) a) (plan (task X d) a).2 := by
  intro t
  let A := (X.live t).filter fun u => X.height u = a
  have hc : live (slice (task X d) a) t ⊆ A.image (raw X) := by
    intro i hi
    obtain ⟨hi,ht⟩ := Layer.mem_live.mp hi
    obtain ⟨hi,he⟩ := mem_slice.mp hi
    obtain ⟨u,rfl⟩ := (mem_data X).mp hi
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨X.mem_live.mpr ht,he⟩,rfl⟩
  apply (card_le_card hc).trans
  apply card_image_le.trans
  change A.card ≤ ⌊Machine.peak (rows X) / a⌋₊
  rw [peak_eq]
  apply Nat.le_floor
  rw [le_div_iff₀ (class_pos X ha)]
  calc
    _ = ∑ _u ∈ A, a := by simp
    _ = ∑ u ∈ A, X.height u := sum_congr rfl fun _ hu => (mem_filter.mp hu).2.symm
    _ ≤ X.load t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => (X.pos i).le)
    _ ≤ _ := X.load_le_peak _

theorem good [Nonempty (Fin n)] (hd : 0 < d) (ha : a ∈ classes (task X d)) :
    Good (plan (task X d) a) (slice (task X d) a) := by
  have hs := slice_sub (task X d) a
  refine ⟨steps_pos X hd,(data_valid X _).sub hs.subset,(data_pos X _).sub hs.subset,
    (data_tagged X _).sub hs.subset,?_,slice_cap X ha,?_⟩
  · apply List.Nodup.sublist hs
    rw [data_eq]
    exact (List.nodup_finRange _).map (raw_inj X)
  exact fun _ hi _ hj => (mem_slice.mp hi).2.trans (mem_slice.mp hj).2.symm

theorem mem_build : o ∈ build q ↔ ∃ a ∈ classes q, o ∈ emit q a := by simp [build]

theorem built_nodup (q : Task) : (build q).Nodup := List.nodup_dedup _

end DSA.Queue.Global
