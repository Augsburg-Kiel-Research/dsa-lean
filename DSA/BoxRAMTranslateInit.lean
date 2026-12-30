/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTranslateClear

@[expose] public section

/-!
# Initializing an embedded call from an array header
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def reset : ℕ → Cmd
  | 0 => .skip
  | n+1 => reset n ▷ .atom (.intConst (scratch n) 0)

def fetch (r : DstReg) : Cmd :=
  .atom (.intConst r r.val) ▷ .atom (.loadInt r r)

def header : Cmd := fetch 12 ▷ fetch 13 ▷ fetch 14 ▷ fetch 15
def init : Cmd :=
  (reset 12 ▷ header) ▷ .atom (.intConst 19 0) ▷ .atom (.intConst 20 1) ▷
    .atom (.intConst 21 2) ▷ .atom (.intBinary .add 17 12 20) ▷ .atom (.intMove 18 17)

theorem reset_spec (t : Target) (J : Input) (hn : n ≤ 32) :
    ∃ w, Exec J (reset n) t w (3*n) ∧ w.mem = t.mem ∧
      w.out = t.out ∧ ∀ i : DstReg, i.val < n → w.reg i = 0 := by
  induction n with
  | zero => exact ⟨t,Exec.skip _,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,he,hm,ho,hz⟩ := ih (by omega)
    rw [reset,Nat.mul_succ]
    refine ⟨_,he.seq (Exec.const J w (scratch n) 0),hm,ho,?_⟩
    intro i hi
    have hh : (scratch n).val = n := Nat.mod_eq_of_lt hn
    by_cases h : i = scratch n
    · simp [Frame.put,h]
    · have hne : i.val ≠ n := fun he => h (Fin.ext (he.trans hh.symm))
      exact (Function.update_of_ne h _ _).trans (hz i (by omega))

theorem fetch_spec (J : Input) (r : DstReg) (h : Has t m) (hm : Small B m) :
    Exec J (fetch r) t ((t.put r r.val).put r (m r.val)) (32*span B) := by
  have he := Exec.load J (t.put r r.val) r r r.val (by simp [Frame.put])
  rw [show (t.put r r.val).mem r.val = m r.val from h _] at he
  refine ((Exec.const J t r r.val).seq he).weaken ?_
  have := short (hm r.val)
  have := short (B:=32) r.isLt.le
  have := span_pos B
  rw [show span 32 = 8 from rfl] at *
  omega

structure Starter (m : Mem) (t : Target) : Prop where
  has : Has t m
  cleared : ∀ i, t.reg (dst i) = 0
  start : t.reg 12 = m 12
  size : t.reg 13 = m 13
  input : t.reg 14 = m 14
  output : t.reg 15 = m 15

theorem header_spec (J : Input) (h : Has t m) (hm : Small B m) :
    ∃ w, Exec J (reset 12 ▷ header) t w (36+128*span B) ∧ Starter m w ∧ w.out = t.out := by
  obtain ⟨u,he,hu,ho,hz⟩ := reset_spec t J (by decide : 12 ≤ 32)
  have hh : Has u m := fun i => by rw [hu,h]
  let a := (u.put 12 (12:ℕ)).put 12 (m 12)
  let b := (a.put 13 (13:ℕ)).put 13 (m 13)
  let c := (b.put 14 (14:ℕ)).put 14 (m 14)
  have hf := (fetch_spec J 12 hh hm).seq ((fetch_spec J 13 (m:=m) (t:=a) hh hm).seq
    ((fetch_spec J 14 (m:=m) (t:=b) hh hm).seq (fetch_spec J 15 (m:=m) (t:=c) hh hm)))
  refine ⟨_,(he.seq hf).weaken (by omega),⟨hh,?_,?_,?_,?_,?_⟩,ho⟩
  · intro i
    have hn (r : DstReg) (hr : 12 ≤ r.val) : dst i ≠ r := by
      intro hi
      have := congrArg Fin.val hi
      change i.val = r.val at this
      omega
    simp [c,b,a,Frame.put,hn 12 (by decide),hn 13 (by decide),hn 14 (by decide),
      hn 15 (by decide),hz (dst i) i.isLt]
  all_goals simp [c,b,a,Frame.put,Function.update]

theorem init_spec (J : Input) (hl : Layout B I m) (h : Has t m) (hm : Small B m) :
    ∃ w, Exec J init t w (240*span B) ∧ Holds m {} [] w ∧ w.out = t.out := by
  obtain ⟨v,hv,hs,ho⟩ := header_spec J h hm
  let a := ((v.put 19 0).put 20 1).put 21 2
  have h₁ := add J (t:=a) 17 (l:=12) (g:=20) (a:=m 12) (b:=1) hs.start rfl
  have h₂ := Exec.move J (a.put 17 (m 12+1:ℕ)) 18 17
  rw [show (a.put 17 (m 12+1:ℕ)).reg 17 = (m 12+1:ℕ) by simp [Frame.put]] at h₂
  have h₃ := (Exec.const J v 19 0).seq ((Exec.const J _ 20 1).seq
    ((Exec.const J _ 21 2).seq (h₁.seq h₂)))
  refine ⟨_,(hv.seq h₃).weaken ?_,?_,ho⟩
  · have := span_pos B
    have := short hl.top
    have := Exact.sum (m 12) 1
    simp only [show bits (1:ℕ) = 2 from rfl,show bits 1 = 2 from rfl,show bits 2 = 3 from rfl,
      show bits 0 = 1 from rfl] at *
    omega
  · refine ⟨⟨hs.start,hs.size,hs.input,?_,rfl,rfl,rfl⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
    · simp [Frame.put,slot]
    · exact fun i _ => hs.has i
    · intro i
      exact (hs.has _).trans (by rw [hl.free _ (by unfold cell;omega)];rfl)
    · exact fun _ _ => rfl
    · intro i
      exact (hs.has _).trans (by rw [hl.free _ (by unfold slot;omega)];rfl)
    · intro i
      have hn (r : DstReg) (hr : 12 ≤ r.val) : dst i ≠ r := by
        intro hi
        have := congrArg Fin.val hi
        change i.val = r.val at this
        omega
      simp [a,Frame.put,hn 17 (by decide),hn 18 (by decide),hn 19 (by decide),
        hn 20 (by decide),hn 21 (by decide),hs.cleared]
    · exact hs.output
    · simp [Frame.put,slot]

end DSA.RAM.Embed
