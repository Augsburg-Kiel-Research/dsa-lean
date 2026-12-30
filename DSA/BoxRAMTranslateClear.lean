/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTranslateBlock

@[expose] public section

/-!
# Clearing precisely the temporary cells written by a subroutine

There is no bound on the magnitude of an address of a temporary
cell. Popping its address is charged to the original store, and
the visited cells are returned to zero before the next call.
-/
namespace DSA.RAM.Embed
open Block Exact
open scoped DSA.RAM.Block
variable {B a b n k j : ℕ} {I J : Input} {s u v : Source} {t w : Target} {m : Mem}
   {ls : List ℕ} {x : ℤ} {r p : SrcReg}

def pending : Test 32 := ⟨.less,17,18⟩
def body : Cmd :=
  .atom (.intBinary .sub 18 18 21) ▷ .atom (.loadInt 22 18) ▷
    .atom (.storeInt 22 19) ▷ .atom (.storeInt 18 19)
def clean : Cmd := .loop pending body

theorem stack_end (m : Mem) (ls : List ℕ) {j : ℕ} (hj : ls.length ≤ j) :
    stack m ls j = 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [List.length_cons] at hj
    rw [stack,ite_eq_right (by omega),ih (by omega)]

def cleared (m : Mem) (ls : List ℕ) (j : ℕ) (t : Target) :=
  (((t.put 18 (slot m ls.length)).put 22 (cell m j)).write (cell m j) 0).write (slot m ls.length) 0

theorem cleared_holds (h : Holds m s (j::ls) t) :
    Holds m (s.write j 0) ls (cleared m ls j t) := by
  refine ⟨⟨h.start,h.size,h.input,h.bottom,h.zero,h.one,h.two⟩,
    ⟨?_,?_,?_,?_⟩,?_,h.output,by simp [cleared,Frame.put,Frame.write]⟩
  · intro i hi
    exact (Function.update_of_ne (mem_out hi _).2 _ _).trans
      ((Function.update_of_ne (mem_out hi _).1 _ _).trans (h.saved _ hi))
  · intro i
    by_cases he : i = j
    · simp [cleared,Frame.put,Frame.write,he,cell_sep]
    · have hne := mt (cell_inj m (a₁:=i) (a₂:=j)) he
      simp [cleared,Frame.put,Frame.write,cell_sep,hne,h.temp,he]
  · intro i hi
    by_cases he : i = j
    · simp [Frame.write,he]
    · simp [Frame.write,he,h.clear _ (show i ∉ j::ls by simp [hi,he])]
  · intro i
    by_cases he : i = ls.length
    · simp [cleared,Frame.put,Frame.write,he,stack_end _ ls le_rfl]
    · have hne := mt (slot_inj m (a₁:=i) (a₂:=ls.length)) he
      simp [cleared,Frame.put,Frame.write,hne,Ne.symm (cell_sep m j i),h.log,stack,he]
  · intro r
    have hr : dst r ≠ 18 := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = 18 at hh
      omega
    exact (Function.update_of_ne (show dst r ≠ 22 by
      intro he;have hh := congrArg Fin.val he;change r.val = 22 at hh;omega) _ _).trans
      ((Function.update_of_ne hr _ _).trans (h.reg _))

theorem pop (hl : Layout B I m) (h : Holds m s (j::ls) t) (hk : (j::ls).length ≤ B)
    (J : Input) : Exec J body t (cleared m ls j t) (64*span B+16*bits j) := by
  let a := slot m ls.length
  have he : slot m (j::ls).length = a+2 := by simp [a,slot];omega
  have h₁ := Exec.binary J t .sub 18 18 21 (by simp)
  have he' : evaluateInt .sub (slot m (j::ls).length) 2 = a := by
    rw [he];simp [evaluateInt]
  rw [h.cursor,h.two,price,he'] at h₁
  let v := t.put 18 a
  have h₂ := Exec.load J v 22 18 a (by simp [v,Frame.put])
  rw [show v.mem a = cell m j by simp [v,a,Frame.put,h.log,stack]] at h₂
  let w := v.put 22 (cell m j)
  have h₃ := Exec.store J w 22 19 (cell m j) (by simp [w,Frame.put])
  rw [show w.reg 19 = 0 from h.zero] at h₃
  have h₄ := Exec.store J (w.write (cell m j) 0) 18 19 a (by simp [w,v,Frame.write,Frame.put])
  rw [show (w.write (cell m j) 0).reg 19 = 0 from h.zero] at h₄
  refine (h₁.seq (h₂.seq (h₃.seq h₄))).weaken ?_
  have := slot_short hl hk
  have : bits a ≤ 5*span B := slot_short hl (by simp at hk;omega)
  have := cell_short hl j
  have := span_pos B
  dsimp only
  rw [show bits 0 = 1 from rfl,show bits 2 = 3 from rfl]
  omega

def clearing (B : ℕ) (ls : List ℕ) := (ls.length+1)*(80*span B) + 16*mass ls

theorem clean_spec (hl : Layout B I m) (h : Holds m s ls t) (hk : ls.length ≤ B)
    (J : Input) :
    ∃ w, Exec J clean t w (clearing B ls) ∧ w.out = t.out ∧
      (∀ i, i < m 12 → w.mem i = filled m s.out i) ∧ (∀ i, m 12 ≤ i → w.mem i = 0) := by
  induction ls generalizing s t with
  | nil =>
    have hz : pending.eval t = false := by simp [pending,Test.eval,h.bottom,h.cursor,compareInt]
    refine ⟨t,(Exec.done hz).weaken ?_,rfl,h.saved,?_⟩
    · have := slot_short hl hk
      have := span_pos B
      simp only [Test.cost,pending,h.bottom,h.cursor,List.length_nil,clearing,zero_add,one_mul,
        mass,List.map_nil,List.sum_nil,mul_zero,add_zero] at *
      omega
    · intro i hi
      let j := (i - m 12)/2
      have he : i = cell m j ∨ i = slot m j := by unfold j cell slot;omega
      rcases he with he|he
      · rw [he,h.temp,h.clear j (by simp)]
      · rw [he,h.log];rfl
  | cons j ls ih =>
    have hp : pending.eval t = true := by
      simp [pending,Test.eval,h.bottom,h.cursor,compareInt,slot]
    have h₁ := pop hl h hk J
    obtain ⟨w,h₂,ho,hs,hz⟩ := ih (cleared_holds h) (by simp at hk;omega)
    refine ⟨w,(Exec.more hp h₁ h₂).weaken ?_,ho,hs,hz⟩
    have := slot_short hl hk
    have := slot_short hl (Nat.zero_le _)
    have := span_pos B
    simp only [Test.cost,pending,h.bottom,h.cursor,clearing,mass,List.map_cons,List.sum_cons,
      List.length_cons] at *
    rw [Nat.succ_mul (ls.length+1)]
    omega

end DSA.RAM.Embed
