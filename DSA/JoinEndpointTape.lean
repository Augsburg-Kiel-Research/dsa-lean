/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivotTape

@[expose] public section

/-!
# Endpoint orders at the central slot

The binary queue-number table is indexed by the original job
number. The better of the two bounds is selected on the tape
before the result is returned.
-/

namespace DSA.Join.Pivot.Sparse
open Machine Finset
open Machine.Boxing (Item itemCode item)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Request := Data × ℕ × List ℕ
abbrev requestCode := encProd dataCode (encProd encNat (encList encNat))

def labeled (t : ℚ) (ks : List ℕ) (xs : List Item) :=
  arrange ((xs.filter (active t)).map fun i => (i,(ks.getD i.2 0 : ℚ)))

def cost (p : Request) :=
  peak p.1.2.2.2 + (2*(p.2.1:ℚ)+1)*max p.1.2.1 p.1.2.2.1

def byQueue (p : Request) :=
  let xs := p.1.2.2.2.zipIdx
  plan (straight p.1.2.1) (straight p.1.2.2.1) p.1.1 (cost p) (labeled p.1.1 p.2.2 xs) xs

def better (p : Request) :=
  if cost p ≤ (parameters p.1).2.2.2.2.1 then byQueue p else one p.1

abbrev labCode := encProd encRat (encProd (encList encNat) (encList itemCode))

theorem labeled_time : ComputableInPolyTime
    (fun p : ℚ × List ℕ × List Item => labeled p.1 p.2.1 p.2.2) labCode tableCode := by
  have hi := snd (encList encNat) itemCode
  have hl := listGetDWithInput (fst _ _) hi.snd' 0
  have hp := id' (encIn := labCode)
  have he := mapWith (hi.prod (rat_natCast.comp hl)) hp.snd'.fst'
    (filterWith active_time hp.fst' hp.snd'.snd')
  exact (arrange_time.comp he).of_enc_eq (fun _ => rfl)

theorem cost_time : ComputableInPolyTime cost requestCode encRat := by
  have hp := id' (encIn := requestCode)
  have hz := hp.fst'.snd'
  have hm := max_time.comp (hz.fst'.prod hz.snd'.fst')
  have hk := rat_natCast.comp hp.snd'.fst'
  exact rat_add' (peak_time.comp hz.snd'.snd')
    (rat_mul' (rat_add' (rat_mul' (const 2) hk) (const 1)) hm)

theorem byQueue_time : ComputableInPolyTime byQueue requestCode outputCode := by
  have hp := id' (encIn := requestCode)
  have hz := hp.fst'.snd'
  have ht := hp.fst'.fst'
  have hx := (zipIdx rowCode).comp hz.snd'.snd'
  have he := labeled_time.comp (ht.prod (hp.snd'.snd'.prod hx))
  have hg := straight_time.comp hz.fst'
  have hg' := straight_time.comp hz.snd'.fst'
  exact plan_time.comp (hg.prod (hg'.prod (ht.prod (cost_time.prod (he.prod hx)))))

theorem better_time : ComputableInPolyTime better requestCode outputCode := by
  have hp := parameters_time.comp (fst dataCode (encProd encNat (encList encNat)))
  exact ite_decide (rat_le' cost_time hp.snd'.snd'.snd'.snd'.fst') byQueue_time (one_time.comp (fst _ _))

variable {n k : ℕ} {X : Instance (Fin n)} {t b c : ℚ} {tag : Fin n → ℕ}

theorem labeled_spec :
    Stored X Naming.label (X.live t) (position X t tag)
      (labeled t (List.ofFn tag) (rows X).zipIdx) := by
  rw [labeled,input_items]
  have he : (((List.finRange n).map (item X Naming.label)).filter (active t)).map
      (fun i => (i,((List.ofFn tag).getD i.2 0 : ℚ))) =
        cells X ((Nat.cast : ℕ → ℚ) ∘ tag) (middle X t (List.finRange n)) := by
    have hh : active t ∘ item X (Naming.label (ι := Fin n)) = fun i => decide (i ∈ X.live t) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff,X.mem_live]
      unfold active Function.comp
      simp [item,Instance.Active]
      exact and_congr decide_eq_true_iff decide_eq_true_iff
    rw [List.filter_map,hh,List.map_map,cells,middle]
    congr 1
    · funext i
      change (item X Naming.label i, ((List.ofFn tag).getD i.val 0 : ℚ)) = _
      simp [List.getD]
    · apply List.filter_congr
      intro i _
      exact congrArg (@decide (i ∈ X.live t)) (Subsingleton.elim _ _)
  rw [he,arrange_spec Nat.strictMono_cast (full _)]
  exact cells_stored (full _) _

theorem byQueue_spec (hb : 0 < b) (hc : 0 < c)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c)
    (ho : Ordered X t tag) (hk : ∀ i ∈ X.live t, tag i < k) :
    packed X (X.peak+(2*k+1)*max b c)
      (byQueue ((t,b,c,rows X),k,List.ofFn tag)) := by
  let H := X.peak+(2*k+1)*max b c
  have ha (i) (hi : i ∈ X.live t) := mem_range.mpr (hk _ hi)
  have hh (x : ℚ) (hx : x ≤ max b c) : X.peak+(range k).card*(2*x)+x ≤ H := by
    rw [card_range]
    unfold H
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℚ) k)]
  have he : X.peak ≤ H := by
    have he := hh b (le_max_left b c)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (range k).card) hb.le]
  have HS := plan_spec (covered_support hb hl (hh _ (le_max_left b c))
      (fun _ _ => groups_cover hb (Or.inr ho) _ ha))
    (covered_support hc hr (hh _ (le_max_right b c))
      (fun _ _ => groups_cover hc (Or.inr ho) _ ha))
    labeled_spec (stack (rank_inj _ _) he _) (full n)
  obtain ⟨z,hz,hf⟩ := HS
  refine ⟨z,?_,hf⟩
  simp only [byQueue,cost,peak_eq]
  rw [← input_items] at hz
  rw [hz,List.finRange,List.map_ofFn]
  rfl

/-- Corollaries centralqueues and rectsharp, with a separate uniform height on each side. -/
theorem centralqueues :
    ComputableInPolyTime better requestCode outputCode ∧
    ∀ {n k : ℕ} (X : Instance (Fin n)) {t b c : ℚ} (tag : Fin n → ℕ),
      0 < b → 0 < c → (∀ i ∈ side X t false, X.height i = b) →
      (∀ i ∈ side X t true, X.height i = c) → Ordered X t tag →
      (∀ i ∈ X.live t, tag i < k) →
      packed X (min (X.peak+(2*k+1)*max b c) (limit X.peak b c))
        (better ((t,b,c,rows X),k,List.ofFn tag)) := by
  refine ⟨better_time,?_⟩
  intro n k X t b c tag hb hc hl hr ho hk
  simp only [better,parameters,cost,peak_eq]
  split
  · rename_i h
    rw [min_eq_left h]
    exact byQueue_spec hb hc hl hr ho hk
  · rename_i h
    rw [min_eq_right (not_le.mp h).le]
    exact one_spec hb hc hl hr

end DSA.Join.Pivot.Sparse
