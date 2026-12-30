/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotSelectTime

@[expose] public section

namespace DSA.Project.Pivot

open Machine Machine.Boxing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev keepCode := encProd (encProd tsCode (encProd encRat encRat)) encRat
abbrev Input := List Row × ℚ × ℚ × ℚ × ℕ
abbrev inputCode := encProd rsCode (encProd encRat (encProd encRat (encProd encRat encNat)))

def run (z : Input) := test z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem index_time : ComputableInPolyTime (fun z : List ℚ × ℚ => index z.1 z.2)
    (encProd tsCode encRat) encUnary :=
  (length encRat).comp (filterWith (rat_le' (snd _ _) (fst _ _)) (snd _ _) (fst _ _))

set_option maxHeartbeats 600000 in
theorem keep_time : ComputableInPolyTime (fun z : (((List ℚ × ℚ × ℚ) × ℚ) × Row) =>
    keep z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) (encProd keepCode rowCode) encBool := by
  have hc : ComputableInPolyTime (fun z : ((ℚ × ℚ) × Row) =>
      decide (z.1.2 < z.2.2.2 ∧ z.2.2.2 ≤ z.1.1)) (encProd (encProd encRat encRat) rowCode)
      encBool := by unfold rowCode; fun_prop
  have ht := fst (encProd encRat rowCode) encRat
  have hu := crosses_time.comp ((ht.fst'.prod (snd _ _)).prod ht.snd')
  have hp := id' (encIn := encProd keepCode rowCode)
  have he := hp.fst'.fst'.snd'
  have hs := hp.fst'.fst'.fst'
  have hh := bool_and' (hc.comp (he.prod hp.snd'))
    (bool_not.comp (anyWith hu (he.fst'.prod hp.snd') hs))
  have heq := decide_eq' (index_time.comp (hs.prod hp.snd'.fst')) (index_time.comp (hs.prod hp.fst'.snd'))
  exact bool_and' hh heq

theorem run_time : ComputableInPolyTime run inputCode encBool := by
  have hp := fst inputCode rowCode
  have hc := cuts_time.comp ((hp.fst'.prod hp.snd'.fst').prod hp.snd'.snd'.snd'.fst')
  have hd := hc.prod (hp.snd'.fst'.prod hp.snd'.snd'.fst')
  have hs := filterWith keep_time (hd.prod (snd _ _).fst') hp.fst'
  have ht := select_time.comp (hs.prod hp.snd'.snd'.snd'.fst')
  exact allWith (binary_le' (unary_to_binary.comp ((length encRat).comp ht))
    hp.snd'.snd'.snd'.snd') id' (fst _ _)

theorem pivot_test :
    ComputableInPolyTime run inputCode encBool ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) (p : Params),
    let a := run (rows X,p.η,p.h,p.b,p.q)
    (a = true ↔ passes X p (boundaries X p)) ∧
    (∀ T : Finset ℚ, T.card ≤ p.q →
      (∀ i, p.h < X.height i → X.height i ≤ p.η → hit X T i) → a = true) ∧
    (a = true → ∀ y H, X.Fits y H → Nonempty (Partition X p y)) :=
  ⟨run_time,fun X p => ⟨test_spec X p,fun T hq ht => accepts T hq ht,
    fun h _ _ hf => certifies hf h⟩⟩

end DSA.Project.Pivot
