/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMOuter

@[expose] public section

/-!
# Setting up the two cursors from the input tape
-/
namespace DSA.RAM.Strips
open Block Box.Fast
open scoped DSA.RAM.Block
variable {k n d i j a b W : ℕ} {xs ys zs : List ℕ} {p q : ℕ → Bool}
variable {I : Input} {s t : Store}

def init : Cmd :=
  .atom (.intConst 1 1) ▷ .atom (.inputWord 2 0) ▷ .atom (.inputWord 8 1) ▷
  .atom (.intConst 5 2) ▷ .atom (.intBinary .add 3 5 8) ▷ .atom (.intMove 6 3) ▷
  .atom (.intBinary .add 4 3 8)

theorem add_price (h : i+j ≤ W) : price .add i j ≤ 3*width W := by
  have he : evaluateInt .add i j = (i+j:ℕ) := by simp [evaluateInt]
  rw [price,he]
  dsimp only
  have := narrow (i:=i) (W:=W) (by omega)
  have := narrow (i:=j) (W:=W) (by omega)
  have := narrow h
  omega

structure Valid (W k n : ℕ) (xs ys : List ℕ) : Prop where
  size : 2+n+n ≤ W
  small : k ≤ W
  nodup : xs.Nodup
  nodup' : ys.Nodup
  left : ∀ i ∈ xs, i ≤ W
  right : ∀ i ∈ ys, i ≤ W

theorem init_spec (hp : Packed I k n xs ys) (h : Valid W k n xs ys) :
    ∃ t, Exec I init {} t (tick W) ∧ Core I W k n 0 liveAll xs ys t ∧ t.out = [] := by
  let z : Store := {}
  let u := z.put 1 1
  let v := u.put 2 k
  let w := v.put 8 n
  let x := w.put 5 2
  let y := x.put 3 (2+n:ℕ)
  let t := y.put 6 (2+n:ℕ)
  have h₁ := Exec.const I z 1 1
  have h₂ := Exec.read I u 2 0 0 (by simp [u,z,Frame.put,Function.update]) (by rw [hp.size];omega)
  rw [hp.first] at h₂
  have h₃ := Exec.read I v 8 1 1 (by simp [v,u,Frame.put,Function.update]) (by rw [hp.size];omega)
  rw [hp.second] at h₃
  have h₄ := Exec.const I w 5 2
  have h₅ := Exec.binary I x .add 3 5 8 (by simp)
  have hx : x.reg 5 = (2:ℕ) := by simp [x,Frame.put]
  have hx' : x.reg 8 = n := by simp [x,w,Frame.put,Function.update]
  rw [hx,hx',show evaluateInt .add (2:ℕ) n = (2+n:ℕ) by simp [evaluateInt]] at h₅
  have h₆ := Exec.move I y 6 3
  rw [show y.reg 3 = (2+n:ℕ) by simp [y,Frame.put]] at h₆
  have h₇ := Exec.binary I t .add 4 3 8 (by simp)
  have ht : t.reg 3 = (2+n:ℕ) := by simp [t,y,Frame.put,Function.update]
  have ht' : t.reg 8 = n := by simp [t,y,x,w,Frame.put,Function.update]
  rw [ht,ht',show evaluateInt .add (2+n:ℕ) n = (2+n+n:ℕ) by simp [evaluateInt]] at h₇
  have hh := h.size
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇)))))).weaken ?_,?_,rfl⟩
  · have := narrow h.small
    have := narrow (i:=n) (W:=W) (by omega)
    have := narrow (i:=2+n) (W:=W) (by omega)
    have := add_price (i:=2) (j:=n) (W:=W) (by omega)
    have := add_price (i:=2+n) (j:=n) h.size
    have := two W
    rw [show bits 1 = 2 from rfl,show bits 2 = 3 from rfl,show bits (0:ℕ) = 1 from rfl,
      show bits (1:ℕ) = 2 from rfl]
    unfold tick
    omega
  · refine ⟨?_,?_,?_,⟨⟨2,?_,?_,by rw [hp.length];omega,hp.left⟩,h.nodup,h.left⟩,
      ⟨⟨2+n,?_,?_,by rw [hp.equal];omega,hp.right⟩,h.nodup',h.right⟩,
      ?_,?_,fun _ => rfl,h.small,by omega,Nat.zero_le _⟩ <;>
      simp [t,y,x,w,v,u,z,Frame.put,Function.update,hp.length,hp.equal]

end DSA.RAM.Strips
