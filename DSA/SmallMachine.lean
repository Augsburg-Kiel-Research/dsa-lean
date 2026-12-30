/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallOrderTime
public import DSA.SmallGroupSpec

@[expose] public section

/-!
# Sharp small-request theorem with a polynomial-time algorithm

On a table of rational requests the output is a list of rational
addresses in the original order. The empty table gives the empty list.
The bound for nonempty inputs is expressed by taking eleventh powers,
with all quantities in the error bound rational.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (height chooseOrder solution sharp_boxing excess)
open DSA.Box.Sharp (tallest tallest_time)
open DSA.Box.Algorithm (level)
open Layers (hue hue_eq hue_time container_spec)

abbrev Data := Arg × List Item
abbrev dataCode := encProd argCode (encList itemCode)

def address (p : Query) : ℚ :=
  let v := combined p
  (hue v.1 p.2.1 : ℚ) * height p.1.1 p.1.2 + v.2

def addresses (p : Data) := p.2.map fun i => address (p.1,i,p.2)

def pack (xs : List Row) := addresses ((order xs,tallest xs),xs.zipIdx)

@[simp] theorem pack_nil : pack [] = [] := rfl

theorem address_time : ComputableInPolyTime address queryCode encRat := by
  have hp := id' (encIn := queryCode)
  have hc := hue_time.comp (combined_time.fst'.prod hp.snd'.fst')
  exact rat_add' (rat_mul' (rat_natCast.comp (unary_to_binary.comp hc))
    (height_time.comp hp.fst')) combined_time.snd'

theorem addresses_time : ComputableInPolyTime addresses dataCode outputCode := by
  have hp := fst dataCode itemCode
  have hi := snd dataCode itemCode
  have hf := address_time.comp (hp.fst'.prod (hi.prod hp.snd'))
  exact mapWith hf id' (snd _ _)

theorem pack_time : ComputableInPolyTime pack (encList rowCode) outputCode :=
  addresses_time.comp ((order_time.prod tallest_time).prod (zipIdx rowCode))

theorem address_spec {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {xs : List ι} {q : ℕ} {h : ℚ} (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) (i : ι) (hi : i ∈ xs) :
    address (query X tag q h i xs) = Box.Fine.pack X q h xs i := by
  have hm := combined_spec tag i hq hh hn hx
  have hmem := hm.good.perm.mem_iff.mpr hi
  obtain ⟨hl,hil⟩ := container_spec _ i hmem
  simp only [address]
  rw [hm.groups,show (query X tag q h i xs).2.1 = item X tag i from rfl,hue_eq X tag _ _ hmem,← hm.address _ hl hil]
  rfl

theorem addresses_spec {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {xs : List ι} {q : ℕ} {h : ℚ} (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    addresses ((q,h),xs.map (item X tag)) = xs.map (Box.Fine.pack X q h xs) := by
  rw [addresses,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact address_spec X tag hq hh hn hx i hi

theorem pack_eq {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) :
    pack (rows X) = List.ofFn (solution X) := by
  have ht : (rows X).zipIdx = (List.finRange n).map (item X Fin.valEmbedding) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows,item]
  have hq := Box.Fine.order_ge_two (level X.peak (tallest (rows X)))
  rw [pack,order_eq,ht,addresses_spec X Fin.valEmbedding hq (tallest_pos X)
    (List.nodup_finRange _) (fun i _ => height_le_tallest X i)]
  rw [List.finRange,List.map_ofFn]
  rfl

/-- Theorem 5 of Jansen and Mömke, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1).
The dyadic logarithm k = 1 + floor(log₂(L/h)) is the
binary length of floor(L/h). The additive error is at most
10²⁷ h^(3/11) k^(12/11) L^(8/11). -/
theorem sharper_boxing :
    ComputableInPolyTime pack (encList rowCode) outputCode ∧
    ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)),
    let L := X.peak
    let h := tallest (rows X)
    ∃ (y : Fin n → ℚ) (E : ℚ), pack (rows X) = List.ofFn y ∧
      X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
      E^11 ≤ (10^27)^11 * h^3 * (level L h + 1)^12 * L^8 := by
  refine ⟨pack_time,?_⟩
  intro n hn X
  exact ⟨solution X,excess X.peak (tallest (rows X)),pack_eq X,sharp_boxing X⟩

end DSA.Machine.Boxing.Fine
