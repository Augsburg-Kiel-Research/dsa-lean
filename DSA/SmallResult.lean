/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallColumnSpec

@[expose] public section

/-!
# Recording rational offsets across the last three grouping steps

For a fixed query label the offset accrued in a lift is its local row
number times the input height. Outside a class the recorded offset is
zero, so a merge adds the offsets of the constituent classes.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)
open Layers (Result resultCode Problem problem Agrees merge merge_time)

def result (u : ℚ) (p : Problem) : Result :=
  let z := run p
  (z.1,u * value z.2)

def step (b s : ℕ) (u : ℚ) (i : Item) (a : Result) : Result :=
  let z := advance b s i (a.1,[])
  (z.1,u * value z.2 + a.2)

theorem result_time : ComputableInPolyTime (fun p : ℚ × Problem => result p.1 p.2)
    (encProd encRat problemCode) resultCode := by
  have hz := run_time.comp (snd encRat problemCode)
  exact hz.fst'.prod (rat_mul' (fst _ _) (Layers.value_time.comp hz.snd'))

abbrev stepCode := encProd Walk.configCode (encProd encRat (encProd itemCode resultCode))

theorem step_time : ComputableInPolyTime
    (fun p : Params × ℚ × Item × Result => step p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    stepCode resultCode := by
  have hp := id' (encIn := stepCode)
  have ha := hp.snd'.snd'.snd'
  have hz := advance_time.comp (hp.fst'.prod (hp.snd'.snd'.fst'.prod (ha.fst'.prod (const []))))
  exact hz.fst'.prod (rat_add' (rat_mul' hp.snd'.fst' (Layers.value_time.comp hz.snd')) ha.snd')

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {p k b s : ℕ} {h u : ℚ} {i : ι} {xs : List ι}
    {v : Trays ι} {a : Result}

theorem result_spec (tag : ι ↪ ℕ) (i : ι) (hp : 8 ≤ p) (hu : 0 < u) (hk : 0 < k)
    (hk' : k ≤ 4*p) (hn : xs.Nodup)
    (hw : ∀ j ∈ xs, Box.Fine.Near p (u/2^level h (X.height j)) (X.height j)) :
    Agrees X tag (k*u) i xs (Box.Fine.column X p h u k xs)
      (result u (problem X tag p h k i xs)) := by
  have hg := (Box.Fine.column_bound hp hu hk hk' hn hw).1
  have he := run_spec tag i (by omega : 0 < p) hu hk hn hw
  refine ⟨hg,he.groups,?_,?_⟩
  · intro l hl hi
    rw [he.address l hl hi]
    change _ = u * value (run (problem X tag p h k i xs)).2
    ring
  · intro hi
    have hna := he.fresh (fun hj => hi (hg.perm.mem_iff.mp hj))
    simp [result,hna,value,valueFrom]

theorem step_spec (h : Agrees X tag u i xs v a) (hn : xs.Nodup)
    (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    Agrees X tag (b*u) i xs (Box.Fine.lift X u b s v) (step b s u (item X tag i) a) := by
  have hgs := Box.Fine.groups_nodup (h.good.perm.nodup_iff.mpr hn) h.good.nonempty
  let fs := Box.Fine.unit (onHulls X) b s v.groups
  let out := fs.map List.flatten
  let sel := chosen fs (container out i)
  let r := hue (encode X tag sel) (item X tag i)
  have he : step b s u (item X tag i) a =
      (encode X tag out,u * value (if i ∈ out.flatten then [r] else []) + a.2) := by
    have hm : item X tag i ∈ (encode X tag out).flatten ↔ i ∈ out.flatten := by
      rw [encode,← List.map_flatten,mem_eq]
    unfold step advance
    dsimp only
    rw [h.groups,families_eq _ _ _ hb hs hgs,record]
    dsimp only
    rw [flatten_eq,owner_eq,select_eq]
    simp only [out,fs] at hm
    simp only [hm]
    rfl
  rw [he]
  have hg' := (Box.Fine.lift_spec hn h.good hu hb hs).1
  have hp : fs.flatten.Perm v.groups := (Box.Fine.unit_spec _ hb hs hgs).perm
  have hno : out.flatten.Nodup := hg'.perm.nodup_iff.mpr hn
  refine ⟨hg',rfl,?_,?_⟩
  · intro l hmem hi
    have hit : i ∈ out.flatten := List.mem_flatten.mpr ⟨l,hmem,hi⟩
    obtain ⟨hc,hic⟩ := container_spec out i hit
    have heq : l = container out i := unique_group hno hmem hi hc hic
    subst l
    have hsel : sel ∈ fs ∧ sel.flatten = container out i := chosen_spec hc
    have hin : i ∈ sel.flatten := hsel.2.symm ▸ hic
    have hbox : container sel i ∈ v.groups := hp.mem_iff.mp (List.mem_flatten.mpr
      ⟨sel,hsel.1,(container_spec sel i hin).1⟩)
    have hr : r = Algorithm.color (onHulls X) ∅ sel (container sel i) := hue_eq X tag sel i hin
    change (Algorithm.color (onHulls X) ∅ sel (container sel i) : ℚ) * u +
      v.offset (container sel i) i =
        u * value (if i ∈ out.flatten then [r] else []) + a.2
    rw [ite_eq_left hit,value_cons,hr,h.address _ hbox (container_spec sel i hin).2]
    simp [value,valueFrom,mul_comm]
  · intro hi
    have hm : i ∉ out.flatten := fun hj => hi (hg'.perm.mem_iff.mp hj)
    simp [hm,h.zero hi,value,valueFrom]

end DSA.Machine.Boxing.Fine
