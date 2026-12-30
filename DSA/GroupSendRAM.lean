/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTransmit

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ} {P Q : ℕ → Prop} {rs : List ι}

def sendCode := catChanges ▷ routeOld ▷ accumulateBoth
def sendCost (k l : ℕ) := 3*l+5+(32*l+12+2*totalsCost k l)
def Sent (k l j : ℕ) := CatArea l j ∨ OldArea l j ∨ TouchBoth k j

theorem CatArea.reg (k : ℕ) (hi : i < 128) (h1 : i ≠ 46) (h2 : i ≠ 51) :
    ¬CatArea k i := fun h => moved.reg _ _ hi h2 (h.resolve_left h1)

theorem CatArea.col (k j : ℕ) (hd : d < 32) (he : d ≠ 19) :
    ¬CatArea k (loc d j) :=
  fun h => moved.col (by decide) hd he _ _ (h.resolve_left (by unfold loc;omega))

theorem Stock.cat (h : Stock X tag xs f mass s k B m)
    (ha : Area (CatArea l) m n) : Stock X tag xs f mass s k B n :=
  h.retain ha (CatArea.reg _ (by decide) (by decide) (by decide))
    (fun _ _ => CatArea.col _ _ (by decide) (by decide))
    (fun _ _ => CatArea.col _ _ (by decide) (by decide))
    (fun _ _ => CatArea.col _ _ (by decide) (by decide))

theorem sendCode_spec (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (h : Stock X tag (history.moving++rs) f history.mass s k B m)
    (he : Endpoints X tag (history.moving++rs) w m)
    (hb : ∀ i ∈ history.moving++rs, tag i ≤ B)
    (hc : Column m 15 34 tag history.moving) (hg : Column m 5 5 tag rs)
    (hl : Code w α (m 30)) (hr : Code w β (m 31)) (hp : Code w p (m 38)) :
    let l := (history.moving++rs).length
    let L := history.send X f rs α p
    let H := history.send X f rs p β
    ∃ n, Runs B I sendCode m n (sendCost k l) ∧ Area (Sent k l) m n ∧
      Column n 20 47 tag L.moving ∧ Column n 22 49 tag H.moving ∧
      Vector n 25 k s L.mass ∧ Vector n 26 k s H.mass := by
  obtain ⟨u,hu,ha,ht⟩ := catChanges_spec I hv hm hc hg (by simpa only [List.length_append] using h.short)
  rw [← List.length_append] at ha
  have he' := he.keep ha (fun _ _ => CatArea.col _ _ (by decide) (by decide))
    (fun _ _ => CatArea.col _ _ (by decide) (by decide))
  have hs : Source X tag (history.moving++rs) w B 19 46 u :=
    ⟨he',ht.len,ht.arr,hb,h.short⟩
  have step (i : ℕ) (hi : i < 41) : u i = m i :=
    ha _ (CatArea.reg _ (by omega) (by omega) (by omega))
  obtain ⟨v,hv',hw,hg'⟩ := routeOld_spec (α := α) (β := β) (p := p) I hs
    (by rw [step _ (by decide)];exact hl) (by rw [step _ (by decide)];exact hr)
    (by rw [step _ (by decide)];exact hp)
  obtain ⟨t,ht',hd,hf⟩ := accumulateBoth_spec I hv
    (remains_small hv' hv (remains_small hu hv hm)) ((h.cat ha).routed hw) hg'
  rw [← List.length_append] at hu
  have hh := hu.seq (hv'.seq ht')
  refine ⟨t,hh,?_,hf.left,hf.right,hf.leftMass,hf.rightMass⟩
  intro j hj
  unfold Sent at hj
  rw [hd j (fun h => hj (.inr (.inr h))),hw j (fun h => hj (.inr (.inl h))),
    ha j (fun h => hj (.inl h))]

end DSA.RAM.Grouping
