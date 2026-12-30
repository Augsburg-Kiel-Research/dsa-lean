/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineCost
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Fixed wiring of the first seven programs. The endpoint tape contains
unpadded signed numerator/denominator pairs. The other tape starts with
the accuracy pair, followed by height pairs. The only stream lengths used
as indices are lengths already available at the corresponding stage. -/

variable {n : ℕ} {ε : ℚ} {I J : Input} {e y : List ℤ} {t w : ℕ}

def endpoints (X : Instance (Fin n)) := Sorting.input (Sorting.Ranks.endpoint X) (n+n)
def compact (leading ranks sizes : List ℤ) := (leading ++ ranks) ++ sizes.tail

def join (leading ranks sizes v : List ℤ) :=
  compact leading ranks sizes ++ (v.take 1 ++ v.drop sizes.length)

inductive Front (I J : Input) : List ℤ → List ℤ → ℕ → ℕ → Prop where
  | run {u s r h a f v : List ℤ} {t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℕ}
    (pad : Call Sorting.Padding.program I u t₁)
    (sort : Call Sorting.Ranks.program u.toArray s t₂)
    (rank : Call Scatter.restore s.toArray r t₃)
    (size : Call Height.program J h t₄)
    (lead : Call Height.prefixCode.program J a t₅)
    (events : Call Order.peakCode.program (compact a r h).toArray f t₆)
    (scan : Call Peak.program f.toArray v t₇) (split : (v.length+1)/2 = h.length) :
    Front I J (h.take 1) (join a r h v) (t₁+(t₂+t₃+t₄+t₅+t₆+t₇))
      (inputLength I + volume u + volume s + 2*inputLength J +
        volume (compact a r h) + volume f)

theorem Front.traffic (h : Front I J e y t w) :
    w + volume e + volume y ≤ 4*(inputLength I + inputLength J+t) := by
  cases h with
  | @run u s r h a f v t₁ t₂ t₃ t₄ t₅ t₆ t₇ h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ =>
    have := h₁.volume
    have := h₂.volume
    have := h₃.volume
    have := h₄.volume
    have := h₅.volume
    have := h₆.volume
    have := h₇.volume
    have := volume_split h 1
    have := volume_take v 1
    have := volume_drop v h.length
    simp only [join,compact,← List.drop_one,volume_append]
    omega

variable [Nonempty (Fin n)]

theorem join_eq (X : Instance (Fin n)) (he : 0 < ε) :
    (join (result (Order.leading X ε)) (result (Order.ranks X))
      (result (Order.sizes X ε)) (result (Order.scaled X ε))).toArray =
        encodeInput (Init.data X (Height.d ε)) := by
  obtain ⟨hs,_,_,_,hr⟩ := Order.scale X he
  have hc : compact (result (Order.leading X ε)) (result (Order.ranks X))
      (result (Order.sizes X ε)) = (Init.sheet X (Height.d ε)).input.toList :=
    List.toList_toArray.symm.trans (congrArg Array.toList hs.2.2.2.2.2.2)
  have hh : (result (Order.sizes X ε)).length = n+1 := by rw [hs.2.2.2.2.2.1];simp [output]
  rw [Init.input_eq,join,hc,hh,hr,response]
  simp [output,Nominal.observed,Restore.multiplier,Restore.degree]

theorem front (X : Instance (Fin n)) (he : 0 < ε) :
    ∃ t w, Front (endpoints X) (Height.input X ε) [Height.exponent X ε]
      (encodeInput (Init.data X (Height.d ε))).toList t w ∧
      t ≤ Sorting.Padding.time (Order.rankLength X) + Order.fullTime (Order.totalLength X ε) (Height.d ε) := by
  obtain ⟨hp,ht,ho⟩ := Sorting.Padding.spec (Sorting.Ranks.endpoint X) (n+n)
  obtain ⟨hs,hf,hv,hw,hvout⟩ := Order.scale X he
  have ha := Call.of_run hp
  rw [ho] at ha
  have hb := Call.of_run hs.1
  have hc := Call.of_run hs.2.1
  have hd := Call.of_run hs.2.2.1
  have hg := Call.of_run hs.2.2.2.1
  have h₁ := Call.of_run hf
  have h₂ := Call.of_run hv
  have hh := Front.run ha (by rw [Array.toArray_toList];exact hb) hc hd hg h₁ h₂ (by
    change ((result (Order.scaled X ε)).length+1)/2 = (result (Order.sizes X ε)).length
    rw [hvout,hs.2.2.2.2.2.1];simp [response,output];omega)
  rw [← join_eq X he,List.toList_toArray]
  have hsize : (result (Order.sizes X ε)).take 1 = [Height.exponent X ε] := by
    rw [hs.2.2.2.2.2.1];rfl
  rw [← hsize]
  exact ⟨_,_,hh,Nat.add_le_add ht hw⟩

end DSA.RAM.Peak.Pipeline
