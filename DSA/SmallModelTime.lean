/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallUnitTime
public import DSA.SmallLift
public import DSA.BoxMachineMerge

@[expose] public section

/-!
# One encoded lift with the small-loss unit algorithm

The address calculation reuses the binary digit representation of
the carry. The capacity b is unary throughout this implementation.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank color)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)

def families (p : (ℕ × ℕ) × Cells) : List Cells :=
  (unit (p.1,labels p.2)).map (fun f => f.map (fun h => p.2.getD h.2 []))

theorem families_time : ComputableInPolyTime families (encProd Walk.configCode boxesCode)
    (encList boxesCode) := by
  have he := listGetDWithInput (fst boxesCode itemCode) (snd boxesCode itemCode).snd' []
  have hg := snd Walk.configCode boxesCode
  exact mapWith (mapWith he (fst boxesCode (encList itemCode)) (snd _ _)) hg
    (unit_time.comp ((fst _ _).prod (labels_time.comp hg)))


def advance (b s : ℕ) (q : Item) (z : State) :=
  record q z.2 (families ((b,s),z.1))

abbrev advCode := encProd Walk.configCode (encProd itemCode stateCode)

theorem advance_time :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Item × State => advance p.1.1 p.1.2 p.2.1 p.2.2)
      advCode stateCode := by
  have h := id' (encIn := advCode)
  exact record_time.comp (h.snd'.fst'.prod (h.snd'.snd'.snd'.prod
    (families_time.comp (h.fst'.prod h.snd'.snd'.fst'))))

variable {ι : Type} [DecidableEq ι] {b s : ℕ}

section Labels
variable (X : Instance ι) (tag : ι ↪ ℕ)

theorem families_eq (gs : List (List ι)) (hb : 0 < b) (hs : 0 < s) (hn : gs.Nodup) :
    families ((b,s),encode X tag gs) =
      (Box.Fine.unit (Box.onHulls X) b s gs).map (encode X tag) := by
  obtain ⟨t,ht⟩ := tag_exists tag gs
  unfold families
  dsimp only
  rw [labels_eq X tag ht, unit_spec _ _ hb hs hn,List.map_map]
  apply List.map_congr_left
  intro f hf
  dsimp only [Function.comp_apply,encode]
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  have hm := (Box.Fine.unit_spec (Box.onHulls X) hb hs hn).perm.mem_iff.mp
    (List.mem_flatten.mpr ⟨f,hf,hl⟩)
  have hlt := List.idxOf_lt_length_iff.mpr hm
  change (gs.map _).getD (t l) [] = _
  rw [ht l hm,List.getD_eq_getElem _ _ (by simpa using hlt),List.getElem_map,
    List.getElem_idxOf]


end Labels

variable {X : Instance ι} {tag : ι ↪ ℕ} {u : ℚ} {i : ι} {v : Trays ι}
    {xs : List ι} {z : State} {N M : ℕ}
theorem model_advance (h : Model X tag i u v N M z) (hg : Good X u xs v)
    (hn : xs.Nodup) (hl : xs.length ≤ N) (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    Model X tag i (2*u) (Box.Fine.lift X u b s v) N (M+1)
      (advance b s (item X tag i) z) := by
  have hgs := Box.Fine.groups_nodup (hg.perm.nodup_iff.mpr hn) hg.nonempty
  let fs := Box.Fine.unit (onHulls X) b s v.groups
  let out := fs.map List.flatten
  let sel := chosen fs (container out i)
  let r := hue (encode X tag sel) (item X tag i)
  have he : advance b s (item X tag i) z =
      (encode X tag out, if i ∈ out.flatten then r::z.2 else []) := by
    have hm : item X tag i ∈ (encode X tag out).flatten ↔ i ∈ out.flatten := by
      rw [encode,← List.map_flatten,mem_eq]
    rw [advance,h.groups,families_eq _ _ _ hb hs hgs,record]
    dsimp only
    rw [flatten_eq,owner_eq,select_eq]
    simp only [out,fs] at hm
    simp only [hm]
    rfl
  change Model _ _ _ _ _ _ _ (advance _ _ _ _)
  rw [he]
  have hg' := (Box.Fine.lift_spec hn hg hu hb hs).1
  have hp : fs.flatten.Perm v.groups := (Box.Fine.unit_spec _ hb hs hgs).perm
  have hno : out.flatten.Nodup := hg'.perm.nodup_iff.mpr hn
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro l hmem hi
    have hit : i ∈ out.flatten := List.mem_flatten.mpr ⟨l,hmem,hi⟩
    obtain ⟨hc,hic⟩ := container_spec out i hit
    have heq : l = container out i := unique_group hno hmem hi hc hic
    subst l
    have hsel : sel ∈ fs ∧ sel.flatten = container out i := chosen_spec hc
    have hin : i ∈ sel.flatten := hsel.2.symm ▸ hic
    have hbox : container sel i ∈ v.groups := hp.mem_iff.mp (List.mem_flatten.mpr
      ⟨sel,hsel.1,(container_spec sel i hin).1⟩)
    have hr : r = color (onHulls X) ∅ sel (container sel i) := hue_eq X tag sel i hin
    change (color (onHulls X) ∅ sel (container sel i) : ℚ) * u +
      v.offset (container sel i) i =
        2*u * value (if i ∈ out.flatten then r::z.2 else []) / 2
    rw [ite_eq_left hit,value_cons,hr,h.address _ hbox (container_spec sel i hin).2]
    ring
  · exact fun ha => ite_eq_right (show i ∉ out.flatten from ha)
  · have := h.digits
    dsimp only
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  · intro d hd
    change d ∈ (if i ∈ out.flatten then r::z.2 else []) at hd
    split at hd
    · rename_i hit
      rcases List.mem_cons.mp hd with rfl | hd
      · have hsel : sel ∈ fs := (chosen_spec (container_spec out i hit).1).1
        have hlen := (List.sublist_flatten_of_mem hsel).length_le
        have hr : r ≤ sel.length := by simpa [encode,r] using hue_le (encode X tag sel) (item X tag i)
        exact hr.trans (hlen.trans (hp.length_eq.le.trans (hg.cover.length_le.trans hl)))
      · exact h.small _ hd
    · contradiction


end DSA.Machine.Boxing.Fine
