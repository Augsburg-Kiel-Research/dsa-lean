/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMState

@[expose] public section

/-!
# Advancing one cursor and disabling a selected label
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def read : Cmd :=
  .atom (.inputWord 10 5) ▷ .atom (.intBinary .add 5 5 1) ▷ .atom (.loadInt 11 10)

def record : Cmd :=
  .atom (.emit 10) ▷ .atom (.emit 7) ▷ .atom (.storeInt 10 1) ▷ .atom (.intBinary .sub 9 9 1)

theorem read_spec (h : Core I W k n d p (i::xs) ys s) :
    ∃ t, Exec I read s t (16*width W) ∧ Core I W k n d p xs ys t ∧
      t.reg 9 = s.reg 9 ∧ t.reg 10 = i ∧ t.reg 11 = flag p i ∧ t.out = s.out := by
  obtain ⟨a,hs,he,hb,⟨ha,hv⟩,hr⟩ := h.first.loc
  rw [List.length_cons] at hb he
  let u := s.put 10 i
  let v := u.put 5 (a+1:ℕ)
  have hc := h.put 10 i (by decide)
  have h₁ := Exec.read I s 10 5 a hs ha
  rw [hv] at h₁
  have h₂ := Exec.binary I u .add 5 5 1 (by simp)
  have hu : u.reg 5 = a := by simpa [u,Frame.put,Function.update] using hs
  rw [hu,hc.one,show evaluateInt .add a 1 = (a+1:ℕ) by simp [evaluateInt]] at h₂
  have hi : v.reg 10 = i := by simp [v,u,Frame.put,Function.update]
  have h₃ := Exec.load I v 11 10 i hi
  rw [show v.mem i = flag p i from h.table i] at h₃
  have hv : Core I W k n d p xs ys v := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,h.table,h.small,h.short,h.stage⟩
    · simp [v,u,Frame.put,Function.update,h.zero]
    · simp [v,u,Frame.put,Function.update,h.one]
    · simp [v,u,Frame.put,Function.update,h.chunk]
    · refine ⟨⟨a+1,?_,?_,by omega,hr⟩,(List.nodup_cons.mp h.first.nodup).2,
        fun j hj => h.first.bound _ (List.mem_cons_of_mem _ hj)⟩
      · simp [v,Frame.put]
      · simp [v,u,Frame.put,Function.update,he];omega
    · simpa [v,u,Frame.put,Function.update] using h.other
    · simp [v,u,Frame.put,Function.update,h.phase]
    · simp [v,u,Frame.put,Function.update,h.limit]
  refine ⟨_,(h₁.seq (h₂.seq h₃)).weaken ?_,hv.put 11 _ (by decide),?_,?_,?_,rfl⟩
  · have := inc_price (i:=a) (W:=W) (by omega)
    have := narrow (i:=a) (W:=W) (by omega)
    have := narrow (h.first.bound i List.mem_cons_self)
    have := flag_cost p i
    have := two W
    omega
  · simp [v,u,Frame.put,Function.update]
  · simpa [Frame.put,Function.update] using hi
  · simp [Frame.put]

theorem record_spec (h : Core I W k n d p xs ys s) (ha : s.reg 9 = (a+1:ℕ))
    (hk : a+1 ≤ W) (hi : s.reg 10 = i) (hl : i ≤ W) :
    ∃ t, Exec I record s t (16*width W) ∧
      Core I W k n d (Function.update p i false) xs ys t ∧ t.reg 9 = a ∧
      t.out = (d:ℤ)::(i:ℤ)::s.out := by
  let u := (s.send i).send d
  let v := u.write i 1
  have hu : Core I W k n d p xs ys u := (h.send i).send d
  have hv : Core I W k n d (Function.update p i false) xs ys v := hu.mark i
  have h₁ := Exec.emit I s 10
  rw [hi] at h₁
  have h₂ := Exec.emit I (s.send i) 7
  rw [show (s.send i).reg 7 = d from h.phase] at h₂
  have h₃ := Exec.store I u 10 1 i hi
  rw [hu.one] at h₃
  have h₄ := Exec.binary I v .sub 9 9 1 (by simp)
  rw [show v.reg 9 = (a+1:ℕ) from ha,hv.one,
    show evaluateInt .sub (a+1:ℕ) 1 = a by simp [evaluateInt]] at h₄
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq h₄))).weaken ?_,hv.put 9 _ (by decide),?_,rfl⟩
  · have := narrow hl
    have := narrow (h.stage.trans h.short)
    have := dec_price hk
    have := two W
    rw [show bits 1 = 2 from rfl]
    omega
  · simp [Frame.put]

end DSA.RAM.Strips
