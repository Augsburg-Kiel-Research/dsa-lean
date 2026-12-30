/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeCentralTape

@[expose] public section

/-!
# Heights one, two and three with an arbitrary central family

The one-slot algorithm acts on the entire joint instance. In
particular, the lifetime of a box may cross the specified slot
even if all its members avoid it. Such boxes are automatically
included among the central objects by the one-slot algorithm.
-/
namespace DSA.Machine.Boxing.Fine.Three.Central
open DSA.Join.Pivot DSA.Join.Pivot.Sparse
open DSA.Box.Fine.Three (Class accuracy order_ge_two excess excess_bound excess_square groups)
open DSA.Box.Algorithm (level Good Trays)
open Layers (Cells encode container Agrees)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

open Outside (Label names omitted items)
open Finset
open scoped Classical

variable {n : ℕ} {X : Instance (Fin n)} {t : ℚ} {τ : List (Fin n) ↪ ℕ}

theorem agrees (hx : ∀ i, ¬X.Active i t → Class (X.height i)) (i : Fin n) :
    Agrees X Fin.valEmbedding 6 i (omitted X t) (trays X t)
      (all (accuracy (level X.peak 1),item X Fin.valEmbedding i,
        Outside.outside t (items X))) := by
  rw [Outside.outside_eq]
  have hn := (Outside.omitted_perm X t).nodup_iff.mpr (nodup_toList _)
  exact all_spec Fin.valEmbedding i (order_ge_two _) hn
    (fun j hj => hx j ((Outside.mem_omitted j).mp hj))

theorem table_spec (hl : 1 ≤ X.peak) (hx : ∀ i, ¬X.Active i t → Class (X.height i))
    (ht : ∀ l ∈ (trays X t).groups, τ l = (trays X t).groups.idxOf l) :
    let v := trays X t
    let Y := joint X t v (by norm_num : (0:ℚ)<6)
    ∃ z : Label X t v → ℚ,
      (∀ j, Sparse.read (table (setup t X.peak (items X)) (encode X Fin.valEmbedding v.groups))
        (item Y (names X t v τ) j) = z j) ∧
      Y.Fits (fun j => (z j : ℝ)) (X.peak+error X.peak:ℚ) := by
  let v := trays X t
  let : Naming (Label X t v) := ⟨names X t v τ⟩
  have hb : (0:ℚ)<6 := by norm_num
  let Y := joint X t v hb
  obtain ⟨ys,hys,he⟩ := Outside.objects_eq hb ht (trays_spec hx).good
  obtain ⟨hw,hu,_⟩ := span_ok hl
  have hp : Y.peak ≤ X.peak+excess X.peak := joint_peak hl hx
  have hc : Y.peak*6 ≤ (span X.peak)^2 :=
    (mul_le_mul_of_nonneg_right hp hb.le).trans hu
  have hd : Y.peak+4*span X.peak+5*max (6:ℚ) 6 ≤ X.peak+error X.peak := by
    rw [max_self,error];linarith
  obtain ⟨z,hz,hf⟩ := standard_plan hb hb hw hc (side_height X t v hb)
    (side_height X t v hb) hd hys
  refine ⟨z,?_,hf⟩
  intro j
  dsimp only [table,setup,standard]
  rw [he]
  rw [show Naming.label (ι := Label X t v) = names X t v τ from rfl] at hz
  rw [hz]
  exact Outside.read_all hys z j

set_option maxHeartbeats 600000 in
theorem run_spec (hl : 1 ≤ X.peak) (hx : ∀ i, ¬X.Active i t → Class (X.height i)) :
    packed X (X.peak+error X.peak) (run (t,rows X)) := by
  let v := trays X t
  have hb : (0:ℚ)<6 := by norm_num
  have hg := (trays_spec hx).good
  obtain ⟨τ,hτ⟩ := Layers.tag_exists Fin.valEmbedding v.groups
  obtain ⟨z,hr,hf⟩ := table_spec hl hx hτ
  let p := setup t X.peak (items X)
  let y (i) := atItem p (item X Fin.valEmbedding i)
  have he (i) : ∃ (j : Label X t v) (o : ℚ), y i = z j + o ∧
      ((∃ h : i ∈ X.live t, j = .inl ⟨i,h⟩ ∧ o = 0) ∨
      (∃ l : TraysId v, j = .inr l ∧ i ∈ l.val ∧ o = v.offset l.val i)) := by
    have hu := agrees hx i
    let r := all (accuracy (level X.peak 1),item X Fin.valEmbedding i,
      Outside.outside t (items X))
    change ∃ j o, Sparse.read (table p r.1)
      (Outside.parent t 6 r.1 (item X Fin.valEmbedding i)) + r.2 = z j + o ∧ _
    have hu' : r.1 = encode X Fin.valEmbedding v.groups := hu.groups
    rw [hu']
    by_cases hi : i ∈ X.live t
    · have hnot : i ∉ omitted X t := fun h =>
        (Outside.mem_omitted _).mp h (X.mem_live.mp hi)
      refine ⟨.inl ⟨i,hi⟩,r.2,?_,Or.inl ⟨hi,rfl,hu.zero hnot⟩⟩
      rw [Outside.parent_fixed hb (τ := τ) hi]
      exact congrArg (· + r.2) (hr _)
    · have hm : i ∈ v.groups.flatten := hg.perm.mem_iff.mpr
        (mem_toList.mpr (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
      obtain ⟨hc,hi'⟩ := Layers.container_spec _ i hm
      let l : TraysId v := ⟨container v.groups i,List.mem_toFinset.mpr hc⟩
      refine ⟨.inr l,r.2,?_,Or.inr ⟨l,rfl,hi',(hu.address _ hc hi').symm⟩⟩
      rw [Outside.parent_box hb hτ hi hc]
      exact congrArg (· + r.2) (hr _)
  choose f o ho using he
  have hu := joint_expansion X t v hb hg (f := f) (o := o) (fun i => (ho i).2)
  refine ⟨y,?_,?_⟩
  · rw [run,parameters,peak_eq]
    change (items X).map (atItem p) = _
    rw [Outside.items_eq,List.map_map,List.finRange,List.map_ofFn]
    rfl
  · have hy : y = Sweep.expand 1 f o z := by
      funext i
      rw [Sweep.expand,one_mul]
      exact (ho i).1
    rw [hy]
    simpa only [one_mul] using hu.restore hf

/-- Corollary threeheights with a specified slot. The slot is a
rational tape input. Each central request may have any positive
rational height. The excess is expressed by a rational square bound. -/
theorem three_heights_central :
    ComputableInPolyTime run Machine.dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) (t : ℚ), 1 ≤ X.peak →
      (∀ i, ¬X.Active i t → Class (X.height i)) →
      let L := X.peak
      ∃ (y : Fin n → ℚ) (E : ℚ), run (t,rows X) = List.ofFn y ∧
        X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧
        0 ≤ E ∧ E^2 ≤ 250000^2 * L * (level L 1 + 1) := by
  refine ⟨run_time,?_⟩
  intro n X t hl hx
  obtain ⟨y,hy,hf⟩ := run_spec hl hx
  exact ⟨y,error X.peak,hy,hf,error_bound hl⟩

end DSA.Machine.Boxing.Fine.Three.Central
