/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderBill

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n : ℕ} {ε : ℚ} (X : Instance (Fin n))

def rankLength := inputLength (Sorting.input (Sorting.Ranks.endpoint X) (n+n))
def totalLength (ε : ℚ) := rankLength X + Height.N X ε

def ordered := Sorting.Ranks.first (Sorting.Ranks.endpoint X) (n+n)
def ranks := Sorting.Ranks.second (Sorting.Ranks.endpoint X) (n+n)
def sizes (ε : ℚ) := runFor Height.program (Height.input X ε) (Height.time (Height.N X ε) (Height.d ε))
def leading (ε : ℚ) :=
  runFor Height.prefixCode.program (Height.input X ε) (Height.prefixTime (Height.N X ε) (Height.d ε))

def assembled (ε : ℚ) :=
  ((result (leading X ε) ++ result (ranks X)) ++ (result (sizes X ε)).tail).toArray

def setupCost (ε : ℚ) := Sorting.Ranks.time (rankLength X) + Height.time (Height.N X ε) (Height.d ε)
    + Height.prefixTime (Height.N X ε) (Height.d ε)
def setupTime (ε : ℚ) := (ordered X).time + (ranks X).time + (sizes X ε).time + (leading X ε).time

def Setup (ε : ℚ) : Prop :=
  (ordered X).status = .halted ∧ (ranks X).status = .halted ∧ (sizes X ε).status = .halted ∧
  (leading X ε).status = .halted ∧ setupTime X ε ≤ setupCost X ε ∧
  result (sizes X ε) = Height.exponent X ε :: output (Near.size X (Height.d ε)) ∧
  assembled X ε = (ranked X (Near.size X (Height.d ε)) (Height.d ε)).input

theorem setup (he : 0 < ε) : Setup X ε := by
  obtain ⟨hu,hv,hr,ht⟩ := Sorting.Ranks.rank_endpoints X
  obtain ⟨hh,ho,hq⟩ := Height.round_heights X he
  obtain ⟨hp,hc,hw⟩ := Height.prefix_run X he
  refine ⟨hu,hv,hh,hp,Nat.add_le_add (Nat.add_le_add ht hq) hc,ho,?_⟩
  have ha : result (leading X ε) = [↑n,↑(Height.d ε)] := hw
  have hb : result (ranks X) = output (Near.left X) ++ output (Near.right X) := hr
  have hi : result (sizes X ε) = Height.exponent X ε :: output (Near.size X (Height.d ε)) := ho
  rw [assembled,ha,hb,hi,Sheet.input_eq]
  rfl

def eventTime (n d : ℕ) := time peakCode.program n (32*n*d) (precision d)
def events (ε : ℚ) := runFor peakCode.program (assembled X ε) (eventTime n (Height.d ε))
def scaled (ε : ℚ) := runFor Peak.program (result (events X ε)).toArray (work (Height.d ε) n)

variable [Nonempty (Fin n)]

def Scaled (ε : ℚ) : Prop :=
  let d := Height.d ε
  let D := Sweep.D (Near.quarter d / 8)
  let Z := Near.compact X d
  Setup X ε ∧ (events X ε).status = .halted ∧ (scaled X ε).status = .halted ∧
    setupTime X ε + (events X ε).time + (scaled X ε).time ≤ fullTime (totalLength X ε) d ∧
    result (scaled X ε) = response D Z (Near.size X d)

theorem scale (he : 0 < ε) : Scaled X ε := by
  let d := Height.d ε
  have hd := Height.dp he
  have hs := setup X he
  have ho := hs.2.2.2.2.2.2
  obtain ⟨ha,ht,_,e,he',hy⟩ := sorted_compact X hd le_rfl
  rw [← ho] at ha ht hy
  have h₁ : (result (events X ε)).toArray =
      input e (Near.size X d) (Sweep.D (Near.quarter d / 8)) := hy
  have hc := Peak.compact he' hd
  unfold Correct at hc
  rw [← h₁] at hc
  obtain ⟨hb,hw,hres,_⟩ := hc
  have hn : n ≤ rankLength X + Height.N X ε := by have := Height.room X ε;omega
  have hh := Nat.add_le_add (Nat.add_le_add hs.2.2.2.2.1 ht) hw
  exact ⟨hs,ha,hb,hh.trans (bill_le hd hn),hres⟩

end DSA.RAM.Peak.Order
