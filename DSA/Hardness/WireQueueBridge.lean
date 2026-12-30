/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeFast

public import DSA.Hardness.WireAnswerQuery

@[expose] public section

namespace DSA.Hardness.Wire
namespace QueueSearch
open Turing.MultiTapeTM ComputableInPolyTime Machine Batch


def row (u : Job) : Machine.Row := (u.1,u.2.1,u.2.2)

def call (x : Query) (M : ℕ) : Tape :=
  Fast.inputCode (M,1/(x.1:ℚ),x.2.2.map row)

def answerDecoder : Decoder Code.resultCode := Decoder.rat.pair Decoder.rat.list

def ok (x : Query) (w : Tape) :=
  (List.range x.2.2.length).all fun i =>
    decide ((answerDecoder.decode w).2.getD i 0 + ((x.2.2.getD i (0,0,0)).2.2 : ℚ) ≤
      (1+1/(x.1:ℚ))*x.2.1)

theorem call_time : ComputableInPolyTime (Function.uncurry call) (encProd encQuery encUnary)
    encBits := by
  have x := fst encQuery encUnary
  have a := rat_div' (const 1) (rat_natCast.comp x.fst')
  have rows : ComputableInPolyTime (fun z : Query × ℕ => z.1.2.2.map row)
      (encProd encQuery encUnary) (encList rowCode) := by
    apply mapWithInput x.snd'.snd'
    have r := snd (encProd encQuery encUnary) encBinaryJob
    exact (rat_natCast.comp r.fst').prod
      ((rat_natCast.comp r.snd'.fst').prod (rat_natCast.comp r.snd'.snd'))
  apply ((unary_to_binary.comp (snd encQuery encUnary)).prod (a.prod rows)).of_enc_eq
  intro z
  rfl

theorem ok_time : ComputableInPolyTime (Function.uncurry ok) (encProd encQuery encBits)
    encBool := by
  have x := fst encQuery encBits
  have ys := answerDecoder.computableInPolyTime.snd'.comp (snd encQuery encBits)
  have lim := rat_mul' (rat_add' (const 1) (rat_div' (const 1) (rat_natCast.comp x.fst')))
    (rat_natCast.comp x.snd'.fst')
  unfold Function.uncurry ok
  apply allWithInput (range.comp x.snd'.snd'.length_list')
  have z := fst (encProd encQuery encBits) encUnary
  have i := snd (encProd encQuery encBits) encUnary
  exact rat_le' (rat_add' (listGetDWithInput (ys.comp z) i 0) (rat_natCast.comp
    (listGetDWithInput (x.snd'.snd'.comp z) i (0,0,0)).snd'.snd')) (lim.comp z)

variable {x : Query}

theorem call_eq (h : Proper x.2.2) (M : ℕ) :
    call x M = Fast.input (read _ h) (1/(x.1:ℚ)) M := by
  have eq : x.2.2.map row = Machine.rows (read _ h) := by
    apply List.ext_getElem (by simp [Machine.rows])
    intro i hi hj
    simp [Machine.rows,read,row]
  rw [call,eq]
  rfl

theorem ok_iff (hx : Valid x) (A : ℚ) (z : Fin x.2.2.length → ℚ) :
    ok x (Code.resultCode (A,List.ofFn z)) = true ↔
      ∀ i, (z i : ℝ) + (read x.2.2 hx.proper).height i ≤ (1+1/(x.1:ℝ))*x.2.1 := by
  rw [ok,answerDecoder.decode_enc,List.all_eq_true]
  have at_i (i : Fin x.2.2.length) :
      decide ((List.ofFn z).getD i.val 0 + ((x.2.2.getD i.val (0,0,0)).2.2 : ℚ) ≤
        (1+1/(x.1:ℚ))*x.2.1) = true ↔
      (z i : ℝ) + (read x.2.2 hx.proper).height i ≤ (1+1/(x.1:ℝ))*x.2.1 := by
    rw [decide_eq_true_eq,List.getD_eq_getElem _ _ (by simp),
      List.getD_eq_getElem _ _ i.isLt,List.getElem_ofFn]
    rw [← Rat.cast_le (K := ℝ)]
    simp [read]
  exact ⟨fun h i => (at_i i).mp (h i.val (List.mem_range.mpr i.isLt)),
    fun h j m => (at_i ⟨j,List.mem_range.mp m⟩).mpr (h _)⟩

end QueueSearch
end DSA.Hardness.Wire
