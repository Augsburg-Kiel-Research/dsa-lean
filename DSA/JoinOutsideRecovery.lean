/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideObjects

@[expose] public section

/-!
# Restoring addresses of the outside requests

The pointwise machine returns the same encoded group list for
every query. The per-request answer also includes its offset in
the box. This lets us restore the exact rational addresses using
the expansion lemma.
-/

namespace DSA.Join.Pivot.Outside
open Machine Finset Box Box.Algorithm
open Machine.Boxing (Item item)
open Machine.Boxing.Layers (Cells encode label labels owner container)
open Box.Fine (pointwise height chooseOrder excess)
open Sparse
open scoped Classical

abbrev Input := ℚ × ℕ × ℚ × ℚ × ℚ × List Item

def table (p : Input) (gs : Cells) :=
  let B := height p.2.1 p.2.2.1
  let ys := objects B (center p.1 p.2.2.2.2.2) gs
  ys.zip (standard (p.1,p.2.2.2.1,B,B,p.2.2.2.2.1,ys))

def atItem (p : Input) (i : Item) :=
  let t := p.1
  let q := p.2.1
  let h := p.2.2.1
  let v := Boxing.Fine.combined ((q,h),i,outside t p.2.2.2.2.2)
  Sparse.read (table p v.1) (parent t (height q h) v.1 i) + v.2

def boxes (p : Input) := p.2.2.2.2.2.map (atItem p)

theorem read_all {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ}
    {xs : List ι} (hx : Complete xs) (z : ι → ℚ) (i : ι) :
    Sparse.read ((xs.map (item X tag)).zip (xs.map z)) (item X tag i) = z i := by
  apply read_spec (S := xs.toFinset) _ (List.mem_toFinset.mpr (hx.2 i))
  have he : (xs.map (item X tag)).zip (xs.map z) = xs.map (fun j => (item X tag j,z j)) := by
    clear hx
    induction xs <;> simp_all
  rw [he]
  intro p
  simp [eq_comm]

variable {n q : ℕ} {X : Instance (Fin n)} {t h w H : ℚ} {v : Trays (Fin n)}
    (hb : 0 < height q h) {τ : List (Fin n) ↪ ℕ}

def setup (X : Instance (Fin n)) (t : ℚ) (q : ℕ) (h w H : ℚ) : Input :=
  (t,q,h,w,H,items X)

theorem table_spec (ht : ∀ l ∈ v.groups, τ l = v.groups.idxOf l)
    (hg : Good X (height q h) (rest X t).toList v) (hw : 0 < w)
    (hu : (joint X t v hb).peak * height q h ≤ w^2)
    (hh : (joint X t v hb).peak + 4*w + 5*height q h ≤ H) :
    ∃ z : Label X t v → ℚ,
      (∀ j, Sparse.read (table (setup X t q h w H) (encode X Fin.valEmbedding v.groups))
        (item (joint X t v hb) (names X t v τ) j) = z j) ∧
      (joint X t v hb).Fits (fun j => (z j : ℝ)) H := by
  let : Naming (Label X t v) := ⟨names X t v τ⟩
  obtain ⟨ys,hys,he⟩ := objects_eq hb ht hg
  have he' : (joint X t v hb).peak + 4*w + 5*max (height q h) (height q h) ≤ H := by
    rwa [max_self]
  obtain ⟨z,hz,hf⟩ := standard_plan hb hb hw hu (side_height X t v hb)
    (side_height X t v hb) he' hys
  refine ⟨z,?_,hf⟩
  intro j
  dsimp only [table,setup,standard]
  rw [he]
  rw [show Naming.label (ι := Label X t v) = names X t v τ from rfl] at hz
  rw [hz]
  exact read_all hys z j

theorem recovery_spec (ht : ∀ l ∈ v.groups, τ l = v.groups.idxOf l)
    (hg : Good X (height q h) (rest X t).toList v)
    (ha : ∀ i, Boxing.Layers.Agrees X Fin.valEmbedding (height q h) i
      (omitted X t) v (Boxing.Fine.combined (Boxing.Fine.query X Fin.valEmbedding q h i (omitted X t))))
    {z : Label X t v → ℚ}
    (hr : ∀ j, Sparse.read (table (setup X t q h w H) (encode X Fin.valEmbedding v.groups))
      (item (joint X t v hb) (names X t v τ) j) = z j)
    (hf : (joint X t v hb).Fits (fun j => (z j : ℝ)) H) :
    packed X H (boxes (setup X t q h w H)) := by
  let y (i) := atItem (setup X t q h w H) (item X Fin.valEmbedding i)
  have he (i) : ∃ (j : Label X t v) (o : ℚ), y i = z j + o ∧
      ((∃ h : i ∈ X.live t, j = .inl ⟨i,h⟩ ∧ o = 0) ∨
      (∃ l : TraysId v, j = .inr l ∧ i ∈ l.val ∧ o = v.offset l.val i)) := by
    have hu := ha i
    dsimp only [y,atItem]
    have hx : outside (setup X t q h w H).1 (setup X t q h w H).2.2.2.2.2 = (omitted X t).map
        (item X Fin.valEmbedding) := outside_eq _ _
    rw [hx]
    let r := Boxing.Fine.combined (Boxing.Fine.query X Fin.valEmbedding q h i (omitted X t))
    change ∃ j o, Sparse.read (table (setup X t q h w H) r.1)
      (parent t (height q h) r.1 (item X Fin.valEmbedding i)) + r.2 = z j + o ∧ _
    have hu' : r.1 = encode X Fin.valEmbedding v.groups := hu.groups
    rw [hu']
    by_cases hi : i ∈ X.live t
    · have hnot : i ∉ omitted X t := fun h => (mem_omitted _).mp h (X.mem_live.mp hi)
      refine ⟨.inl ⟨i,hi⟩,r.2,?_,Or.inl ⟨hi,rfl,hu.zero hnot⟩⟩
      rw [parent_fixed hb (τ := τ) hi,hr]
    · have hm : i ∈ v.groups.flatten := hg.perm.mem_iff.mpr
        (mem_toList.mpr (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
      obtain ⟨hc,hi'⟩ := Boxing.Layers.container_spec _ i hm
      let l : TraysId v := ⟨container v.groups i,List.mem_toFinset.mpr hc⟩
      refine ⟨.inr l,r.2,?_,Or.inr ⟨l,rfl,hi',(hu.address _ hc hi').symm⟩⟩
      rw [parent_box hb ht hi hc,hr]
  choose f o ho using he
  have hu := joint_expansion X t v hb hg (f := f) (o := o) (fun i => (ho i).2)
  refine ⟨y,?_,?_⟩
  · change (items X).map _ = _
    rw [items_eq,List.map_map,List.finRange,List.map_ofFn]
    rfl
  · have hy : y = Sweep.expand 1 f o z := by
      funext i
      rw [Sweep.expand,one_mul]
      exact (ho i).1
    rw [hy]
    simpa only [one_mul] using hu.restore hf

end DSA.Join.Pivot.Outside
