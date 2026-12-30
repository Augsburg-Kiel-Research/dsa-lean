/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMInput

@[expose] public section

/-!
# Reading recovery records on the binary RAM
-/
namespace DSA.RAM.Recover
open Block
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}
variable {a h : ℕ} {z : Job} {js : List Job} {I : Input}
variable {s t : Store}
open Strips (width narrow two)

def start : Cmd :=
  .atom (.intConst 1 1) ▷ .atom (.intConst 2 1) ▷ .atom (.inputSize 3) ▷ .atom (.inputWord 4 0)

def load : Cmd := get 7 ▷ get 8 ▷ get 9 ▷ get 10 ▷ get 11

theorem start_spec (hi : 0 < I.size) (he : I[0] = (b:ℤ)) (ha : I.size ≤ W) (hb : b ≤ W) :
    ∃ t, Exec I start {} t (16*width W) ∧ Ready I b 1 0 0 t ∧ t.out = [] := by
  let z : Store := {}
  let x := z.put 1 1
  let y := x.put 2 1
  let u := y.put 3 I.size
  have hh := Exec.read I u 4 0 0 (by simp [u,y,x,z,Frame.put,Function.update]) hi
  rw [he] at hh
  refine ⟨_,((Exec.const I z 1 1).seq ((Exec.const I x 2 1).seq
    ((Exec.length I y 3).seq hh))).weaken ?_,?_,rfl⟩
  · have := narrow ha
    have := narrow hb
    have := two W
    rw [show bits (0:ℕ) = 1 from rfl,show bits 1 = 2 from rfl]
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> simp [u,y,x,z,Frame.put,Function.update]

theorem load_spec (hs : Ready I b a h d s) (ha : I.size ≤ W) (hz : Small l r c W z)
    (ht : Strips.Stream I a (payload l r c (z::js))) :
    ∃ t, Exec I load s t (40*width W) ∧ Ready I b (a+5) h d t ∧ Loaded l r c z t ∧
      t.out = s.out ∧ Strips.Stream I (a+5) (payload l r c js) := by
  obtain ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,⟨h₃,e₃⟩,⟨h₄,e₄⟩,⟨h₅,e₅⟩,ht⟩ := ht
  have hnew : z.1.toNat ≤ W := by
    have : z.1.toNat ≤ 1 := by cases z.1 <;> decide
    omega
  obtain ⟨x₁,q₁⟩ := get_spec 7 (by decide) hs.toBase h₁ e₁ ha hnew
  obtain ⟨x₂,q₂⟩ := get_spec 8 (by decide) q₁ h₂ e₂ ha hz.label
  obtain ⟨x₃,q₃⟩ := get_spec 9 (by decide) q₂ h₃ e₃ ha hz.start
  obtain ⟨x₄,q₄⟩ := get_spec 10 (by decide) q₃ h₄ e₄ ha hz.stop
  obtain ⟨x₅,q₅⟩ := get_spec 11 (by decide) q₄ h₅ e₅ ha hz.row
  refine ⟨_,(x₁.seq (x₂.seq (x₃.seq (x₄.seq x₅)))).weaken (by omega),
    ⟨q₅,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,rfl,ht⟩ <;>
      simp [got,Frame.put,Function.update,hs.count,hs.endAt]

end DSA.RAM.Recover
