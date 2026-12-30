/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupClip

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R : ℕ}

def totals (a b d : ℕ) := duplicate 24 52 d ▷ gather a b d
def totalsCost (k l : ℕ) := 3*k+2+(3*l+2)

theorem totals_spec (I : Words) (hm : Small B m) (hk : m 52 = k)
    (hu : Vector m 24 k s mass) (h : Loads X tag xs f mass s k B a b m)
    (l : Gathering a b d) (he : 24 ≠ d)
    (ft : Fit (addr d (reg 51)) := by decide) :
    ∃ n, Runs B I (totals a b d) m n (totalsCost k xs.length) ∧
      Area (moved (loc d) k) m n ∧ Vector n d k s (collect X f mass xs) := by
  obtain ⟨v,hv,ht⟩ := duplicate_spec I hm hk (by decide : 24 < 32)
    l.dst he (by decide) (by decide) (ft := ft)
  obtain ⟨u,hw,ha,hh⟩ := gather_spec I (h.keep l ht.area) l (hu.copy ht)
  have he' := hv.seq hw
  exact ⟨u,he',ht.area.trans ha,hh⟩

def prepareRows := totals 15 34 0 ▷ clip

theorem prepareRows_spec (I : Words) (hm : Small B m)
    (hk : m 52 = R+1) (hn : m 1 = k) (hr : k ≤ R)
    (hu : Vector m 24 (R+1) s history.mass)
    (h : Loads X tag history.moving f history.mass s (R+1) B 15 34 m)
    (hc : Code s (τ^18) (m 0)) (hs : 0 < s) (hrow : ∀ i, m (loc 1 (tag i)) = f i) :
    ∃ n, Runs B I prepareRows m n (totalsCost (R+1) history.moving.length+(4*k+3)) ∧
      Area (moved (loc 0) (R+1)) m n ∧
      Board s τ tag ⟨k,f,history.load X f k τ⟩ n := by
  obtain ⟨v,hv,ha,hw⟩ := totals_spec (d := 0) I hm hk hu h (by constructor <;> decide) (by decide)
  have h0 := ha 0 (moved.reg _ _ (by decide) (by decide))
  have h1 := (ha 1 (moved.reg _ _ (by decide) (by decide))).trans hn
  obtain ⟨u,he,hu',hl,hz⟩ := clip_spec I h1 (h0.trans_le (hm 0)) (hn.symm.trans_le (hm 1))
  have hab : Area (moved (loc 0) (R+1)) m u := by
    refine ha.trans (hu'.mono ?_)
    rintro j (h|⟨j,hj,h⟩)
    · exact .inl h
    · exact .inr ⟨j,by omega,h⟩
  have ht := hv.seq he
  refine ⟨u,ht,hab,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [hab 0 (moved.reg _ _ (by decide) (by decide))]; exact hc
  · exact (hab 1 (moved.reg _ _ (by decide) (by decide))).trans hn
  · intro j hj
    change j ≤ k at hj
    change Code s (history.load X f k τ j) _
    unfold History.load
    by_cases hlt : j < k
    · rw [ite_eq_left hlt,hl j hlt,h0]
      exact hc.min (hw _ (by omega)) hs
    · have eq : j = k := by omega
      subst j
      rw [ite_eq_right (lt_irrefl k),hz]
      exact Code.zero _
  · simp [History.load]
  · intro j hj
    change k ≤ j at hj
    simp [History.load,not_lt.mpr hj]
  · intro i
    rw [hab _ (moved.col (by decide) (by decide) (by decide) _ _)]
    exact hrow i

end DSA.RAM.Grouping
