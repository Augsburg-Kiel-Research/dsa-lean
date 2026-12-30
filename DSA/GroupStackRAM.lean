/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupReserveRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ}

theorem Feed.prepared (h : Feed X s N B tag xs m)
    (hr : Area (moved (loc 0) k) m n) :
    Feed X s N B tag xs n := by
  refine ⟨(hr 5 (moved.reg _ _ (by decide) (by decide))).trans h.length,?_,h.bound,?_,?_⟩
  · intro j hj
    rw [hr _ (moved.col (by decide) (by decide) (by decide) _ _)]
    exact h.labels j hj
  · intro j hj
    rw [hr _ (moved.col (by decide) (by decide) (by decide) _ _)]
    exact h.heights j hj
  · intro j hj
    rw [hr _ (moved.col (by decide) (by decide) (by decide) _ _)]
    exact h.short j hj

def stackCode := prepareRows ▷ fitPass
def stackCost (R n l : ℕ) := totalsCost (R+1) n + (4*R+3) + passCost R l
def StackArea (R N j : ℕ) := j = 51 ∨ ¬Protected R N j

theorem stackCost_le (R n l : ℕ) : stackCost R n l ≤ 20*(R+1)*(n+l+1) := by
  unfold stackCost passCost totalsCost
  nlinarith [Nat.zero_le (R*n),Nat.zero_le (R*l)]

variable [DecidableEq ι]

theorem stackCode_spec (I : Words) (hm : Small B m)
    (hk : m 52 = R+1) (hn : m 1 = k) (hr : k ≤ R)
    (hu : Vector m 24 (R+1) s history.mass)
    (h : Loads X tag history.moving f history.mass s (R+1) B 15 34 m)
    (hc : Code s (τ^18) (m 0)) (hs : 0 < s) (hrow : ∀ i, m (loc 1 (tag i)) = f i)
    (hg : Feed X s N B tag xs m) (ht : ∀ i, X.height i ≤ τ^18) (hN : N ≤ B)
    (hb : (stack X τ k f history xs).count ≤ R) :
    ∃ n, Runs B I stackCode m n (stackCost R history.moving.length xs.length) ∧
      Area (StackArea R N) m n ∧ Board s τ tag (stack X τ k f history xs) n := by
  obtain ⟨u,hv,ha,hd⟩ := prepareRows_spec I hm hk hn hr hu h hc hs hrow
  obtain ⟨v,he,hp,hw⟩ := fitPass_spec I hd (hg.prepared ha) hs ht hN hb
    (hk.symm.trans_le (hm 52)) ((hd.cap.unique hc).trans_le (hm 0)) (hg.length.symm.trans_le (hm 5))
  have hh := hv.seq he
  refine ⟨v,hh.weaken (by unfold stackCost;omega),?_,hw⟩
  intro j hj
  simp only [StackArea,not_or,not_not] at hj
  rw [hp j hj.2]
  apply ha
  rintro (he'|⟨t,ht',he'⟩)
  · exact hj.1 he'
  · exact hj.2.2.2.2.2.2.1 t (by omega) he'

end DSA.RAM.Grouping
