/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeTime

@[expose] public section

/-!
# Polynomial-time packing for heights one, two and three

The accuracy is supplied in binary, even in the three calls to the
unit boxing algorithm. The pointwise version with added central load
is given by DSA.Box.Fine.Three.superpose.
-/
namespace DSA.Machine.Boxing.Fine.Three
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine.Three (Class accuracy order_ge_two excess excess_square pack_bound)
open DSA.Box.Algorithm (level)
open Layers (hue hue_eq hue_time container_spec)

def address (p : Data) : ℚ := (hue (all p).1 p.2.1 : ℚ)*6 + (all p).2

def addresses (p : ℕ × List Item) := p.2.map fun i => address (p.1,i,p.2)

def pack (xs : List Row) := addresses (accuracy (level (peak xs) 1),xs.zipIdx)

@[simp] theorem pack_nil : pack [] = [] := rfl

theorem accuracy_time : ComputableInPolyTime accuracy encUnary encNat := by
  have hl := log_time.comp (unary_to_binary.comp unary_succ)
  exact binary_pow' (const 2) (unary_add' (const 1) (unary_div' (unary_sub' id' hl) (const 2)))

theorem address_time : ComputableInPolyTime address code encRat := by
  have hp := id' (encIn := code)
  have hc := hue_time.comp (all_time.fst'.prod hp.snd'.fst')
  exact rat_add' (rat_mul' (rat_natCast.comp (unary_to_binary.comp hc)) (const 6)) all_time.snd'

theorem addresses_time : ComputableInPolyTime addresses (encProd encNat (encList itemCode))
    outputCode := by
  have hp := fst (encProd encNat (encList itemCode)) itemCode
  have hi := snd (encProd encNat (encList itemCode)) itemCode
  have hf := address_time.comp (hp.fst'.prod (hi.prod hp.snd'))
  exact mapWith hf id' (snd _ _)

theorem pack_time : ComputableInPolyTime pack (encList rowCode) outputCode :=
  addresses_time.comp ((accuracy_time.comp (level_time.comp (peak_time.prod (const 1)))).prod
    (zipIdx rowCode))

theorem addresses_spec {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {xs : List ι} (L : ℚ) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, Class (X.height i)) :
    addresses (accuracy (level L 1),xs.map (item X tag)) =
      xs.map (Box.Fine.Three.pack X L xs) := by
  rw [addresses,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hm := all_spec tag i (order_ge_two (level L 1)) hn hx
  have hmem := hm.good.perm.mem_iff.mpr hi
  obtain ⟨hl,hil⟩ := container_spec _ i hmem
  simp only [Function.comp_apply,address]
  rw [hm.groups,hue_eq X tag _ _ hmem,← hm.address _ hl hil]
  rfl

theorem pack_eq {n : ℕ} (X : Instance (Fin n)) (hx : ∀ i, Class (X.height i)) :
    pack (rows X) = List.ofFn (Box.Fine.Three.pack X X.peak (List.finRange n)) := by
  have ht : (rows X).zipIdx = (List.finRange n).map (item X Fin.valEmbedding) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows,item]
  rw [pack,peak_eq,ht,addresses_spec X Fin.valEmbedding _ (List.nodup_finRange _) (fun i _ => hx i)]
  rw [List.finRange,List.map_ofFn]
  rfl

theorem three_heights :
    ComputableInPolyTime pack (encList rowCode) outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)), (∀ i, Class (X.height i)) →
    let L := X.peak
    ∃ (y : Fin n → ℚ) (E : ℚ), pack (rows X) = List.ofFn y ∧
      X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
      E^2 ≤ 150000^2 * L * (level L 1 + 1) := by
  refine ⟨pack_time,?_⟩
  intro n X hx
  have hL := X.peak_nonneg
  have ht := pack_eq X hx
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    have hl : 1 ≤ X.peak := by
      apply le_trans _ (X.height_le_peak i)
      rcases hx i with he|he|he <;> rw [he] <;> norm_num
    have ha (t : ℚ) : Box.amount X (List.finRange n) t ≤ X.peak := by
      have he : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList :=
        (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
          (by simp)
      rw [show Box.amount X (List.finRange n) t = Box.amount X Finset.univ.toList t from
        (he.map _).sum_eq,Box.amount_finset]
      simpa [Instance.load] using X.load_le_peak t
    have hy := pack_bound hl (List.nodup_finRange _) (fun i _ => hx i) ha
    have hz : 0 ≤ excess X.peak := by unfold excess; positivity
    refine ⟨_,_,ht,⟨?_,?_,?_,?_⟩,hz,excess_square hl⟩
    · exact_mod_cast (show 0 ≤ X.peak + excess X.peak by positivity)
    · intro i
      exact_mod_cast hy.bottom i (List.mem_finRange i)
    · intro i
      exact_mod_cast hy.top i (List.mem_finRange i)
    · intro i j hne hm
      exact_mod_cast hy.sep i (List.mem_finRange i) j (List.mem_finRange j) hne hm
  · exact ⟨_,0,ht,⟨by positivity,fun i => (hn ⟨i⟩).elim,fun i => (hn ⟨i⟩).elim,
      fun i => (hn ⟨i⟩).elim⟩,le_rfl,by rw [zero_pow (by decide : 2 ≠ 0)]; positivity⟩

end DSA.Machine.Boxing.Fine.Three
