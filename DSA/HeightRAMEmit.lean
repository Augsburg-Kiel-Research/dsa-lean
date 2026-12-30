/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMBoot

@[expose] public section

/-!
# Emitting the exponent once and the individual sizes in input order
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def exponent (X : Instance (Fin n)) (ε : ℚ) :=
  if n = 0 then 0 else Round.power X (d ε)

def entry (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) : ℤ :=
  if h : i < n then Near.size X (d ε) ⟨i,h⟩ else 0

def output (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) :=
  exponent X ε :: (List.range i).map (entry X ε)

theorem output_eq (X : Instance (Fin n)) (ε : ℚ) :
    output X ε n = exponent X ε :: List.ofFn fun i => (Near.size X (d ε) i:ℤ) := by
  unfold output
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < n := by simpa using hi
    simp [entry,h]

theorem Max.exponent {z : ℤ} (h : Max X n z) (he : 0 < ε) :
    z - precision n ε = Height.exponent X ε := by
  by_cases hn : n = 0
  · subst n
    have hz : z = 0 := (h.2.resolve_right (by simp)).2
    simp [Height.exponent,precision,hz]
  obtain ⟨j,hj⟩ := Round.greatest X ⟨0,by omega⟩
  have hh : z = rank (X.height j) := by
    obtain ⟨k,_,hk⟩ := h.2.resolve_left (fun h => hn h.1)
    have hle := Machine.Boxing.height_le_tallest X k
    rw [hj] at hle
    exact le_antisymm (hk.trans_le (rank_mono (X.pos k) hle)) (h.1 _ j.isLt)
  rw [Height.exponent,ite_eq_right hn,Round.power,hj,hh,precision,precision_eq (by omega) he]
  exact Round.signedLevel_eq (X.pos _) _ _

theorem exponent_width (X : Instance (Fin n)) (ε : ℚ) :
    bits (exponent X ε) ≤ W X ε := by
  unfold exponent
  split
  · exact (by decide : bits 0 ≤ 10).trans (capacity X ε)
  · exact (Round.power_width X ⟨0,by omega⟩ _).trans (width X ε)

def pivot : Code := .atom (.intBinary .sub 7 7 9) ▷ .atom (.emit 7) ▷ .atom (.intConst 3 2)

def emitOne : Code := fetch ▷ rounded ▷ .atom (.emit 6)

structure Emitting (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) (s : State) : Prop
    extends Ready X ε i s where
  power : s.reg 7 = exponent X ε
  out : s.out = (output X ε i).reverse

variable {s : State} {I : Input} {i : ℕ}

theorem pivot_spec (h : Scanning X ε n s) (he : 0 < ε) :
    ∃ t, Exec I pivot s t (fee (W X ε)) ∧ Emitting X ε 0 t := by
  let u := s.put 7 (exponent X ε)
  have he₁ := Exec.binary I s .sub 7 7 9 (by simp)
  have he₂ := Exec.emit I u 7
  have hu : u.reg 7 = exponent X ε := by simp [u,Frame.put]
  have hz : evaluateInt .sub (s.reg 7) (precision n ε) = exponent X ε := h.best.exponent he
  rw [h.prec,hz] at he₁
  rw [hu] at he₂
  have he₃ := Exec.const I (u.send (exponent X ε)) 3 2
  refine ⟨_,(he₁.seq (he₂.seq he₃)).weaken ?_,((h.toReady.update _).send _).reset,?_,?_⟩
  · apply le_trans _ (linear _)
    have hc : price .sub (s.reg 7) (precision n ε) =
        bits (s.reg 7) + bits (precision n ε) + bits (exponent X ε) := by
      change _ + bits _ + bits (evaluateInt .sub _ _) = _
      rw [hz]
    rw [hc,show bits 2 = 3 by rfl]
    have := h.best.bound ε
    have := wide_size X ε
    have := exponent_width X ε
    have := capacity X ε
    omega
  · simp [Frame.put,Frame.send,Function.update,hu]
  · simp [Frame.put,Frame.send,output,u,h.out]

theorem emit_spec (h : Emitting X ε i s) (hi : i < n) (he : 0 < ε) :
    ∃ t, Exec (input X ε) emitOne s t (fee (5*allowance X ε i)) ∧ Emitting X ε (i+1) t := by
  obtain ⟨u,hu,hr,h₇,ho,ha⟩ := fetch_spec h.toReady hi
  let j : Fin n := ⟨i,hi⟩
  have hp := (Round.repr_pos (X.pos j)).1
  have hh : u.reg 7 = Round.power X (d ε) := by
    rw [h₇,h.power,exponent,ite_eq_right (by omega : n ≠ 0)]
  obtain ⟨v,hv,hres⟩ := rounded_spec (I := input X ε) ha hh
    (by change 0 < (X.height j).num.natAbs;omega) (X.height j).den_pos
  have hv₇ : v.reg 7 = exponent X ε :=
    (hres.reg 7 (by decide) (by decide) (by decide)).trans (h₇.trans h.power)
  have hv₆ : v.reg 6 = (Near.size X (d ε) j:ℤ) := by
    rw [hres.value,Round.quotient_size]
  have hw := Exec.emit (input X ε) v 6
  rw [hv₆] at hw
  refine ⟨_,(hu.seq (hv.seq hw)).weaken ?_,(hr.result hres).send _,hv₇,?_⟩
  · have hb := (Round.size_width X j (dp he)).trans (width X ε)
    have hc : 2*bits (Near.size X (d ε) j)+1 ≤ fee (W X ε) :=
      le_trans (by have := capacity X ε; omega) (linear _)
    apply le_trans (Nat.add_le_add_left ((Nat.add_le_add_left hc _).trans (fee_add _ _)) _)
    apply le_trans (fee_add _ _)
    apply fee_mono
    have hh := Round.work_le X j (dp he)
    have ht := width X ε
    have hl := capacity X ε
    unfold Round.work j at hh
    rw [allowance,dite_eq_left hi]
    omega
  · simp [Frame.send,hres.out,ho,h.out,output,List.range_succ,entry,hi,j]

end DSA.RAM.Height
