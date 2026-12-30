/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPosition

@[expose] public section

/-!
# Descending the balanced mark tree in the array machine

The three changing words are the current interval's offset and
length, followed by the desired rank inside that subtree.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def half := reg 4 / E.lit 2
def cut := half + E.lit 1
def target := reg 3 + half
def lower := set (.lit 5) (reg 5 - E.lit 1) ▷ set (.lit 4) half
def upper :=
  set (.lit 3) (reg 3 + cut) ▷ set (.lit 5) (reg 5 - cut) ▷ set (.lit 4) (reg 4 - cut)
def down := branch .lessEqual (reg 5) half lower upper
def descend := loop (.lit 0) (reg 5) down

structure Range (t : Mem) (a k i : ℕ) : Prop where
  offset : t 3 = a
  size : t 4 = k
  rank : t 5 = i

def Quiet (m t : Mem) := ∀ j, j < 3 ∨ 5 < j → t j = m j

theorem Quiet.refl (m : Mem) : Quiet m m := fun _ _ => rfl

theorem Quiet.trans (h : Quiet m t) (h' : Quiet t u) : Quiet m u :=
  fun i hi => (h' i hi).trans (h i hi)

theorem half_term (h : t 4 = k) : Term B I t half (k/2) :=
  (register h).div (lit 2) (by decide)

theorem cut_term (h : t 4 = k) : Term B I t cut (k/2+1) :=
  (half_term h).add (lit 1)

theorem lower_spec (h : Range t a k i) (hp : 0 < i) (hi : i ≤ k/2) (hb : a+k ≤ B)
    (I : Words) :
    ∃ u, Runs B I down t u 4 ∧ Range u a (k/2) (i-1) ∧ Quiet t u := by
  let v := write t 5 (i-1)
  have he := (register (B:=B) (I:=I) h.rank).le (half_term h.size)
  have h₁ := ((register (B:=B) (I:=I) h.rank).sub (lit 1) hp).assign 5 (by omega)
  have hv : v 4 = k := (write_ne (by decide) _ _).trans h.size
  have h₂ := (half_term (B:=B) (I:=I) hv).assign 4 (by omega)
  have hall := he.use (d:=upper) hi (h₁.seq h₂)
  refine ⟨_,hall.weaken (by decide),⟨?_,write_eq ..,?_⟩,?_⟩
  · exact (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans h.offset)
  · exact (write_ne (by decide) _ _).trans (write_eq ..)
  · exact fun _ hj => (write_ne (by omega) _ _).trans (write_ne (by omega) _ _)

theorem upper_spec (h : Range t a k i) (hi : i < k) (hp : ¬ i ≤ k/2) (hb : a+k ≤ B)
    (I : Words) :
    ∃ u, Runs B I down t u 4 ∧ Range u (a+(k/2+1)) (k-(k/2+1)) (i-(k/2+1)) ∧ Quiet t u := by
  let v := write t 3 (a+(k/2+1))
  let w := write v 5 (i-(k/2+1))
  have he := (register (B:=B) (I:=I) h.rank).le (half_term h.size)
  have h₁ := ((register (B:=B) (I:=I) h.offset).add (cut_term h.size)).assign 3 (by omega)
  have hv : v 4 = k := (write_ne (by decide) _ _).trans h.size
  have hv' : v 5 = i := (write_ne (by decide) _ _).trans h.rank
  have h₂ := ((register (B:=B) (I:=I) hv').sub (cut_term hv) (by omega)).assign 5 (by omega)
  have hw : w 4 = k := (write_ne (by decide) _ _).trans hv
  have h₃ := ((register (B:=B) (I:=I) hw).sub (cut_term hw) (by omega)).assign 4 (by omega)
  have hall := he.miss (c:=lower) hp (h₁.seq (h₂.seq h₃))
  refine ⟨_,hall,⟨?_,write_eq ..,?_⟩,?_⟩
  · exact (write_ne (by decide) _ _).trans ((write_ne (by decide) _ _).trans (write_eq ..))
  · exact (write_ne (by decide) _ _).trans (write_eq ..)
  · exact fun _ hj => (write_ne (by omega) _ _).trans
      ((write_ne (by omega) _ _).trans (write_ne (by omega) _ _))

theorem descend_spec (h : Range t a k i) (hi : i < k) (hb : a+k ≤ B)
    (hd : k < 2^d) (I : Words) :
    ∃ u, Runs B I descend t u (5*k+1) ∧ Quiet t u ∧
      Term B I u target (a + position d k i) := by
  induction d generalizing i a k t with
  | zero => simp at hd;omega
  | succ d ih =>
    rw [pow_succ] at hd
    have hg := register (B:=B) (I:=I) h.rank
    have hz := lit (B:=B) (I:=I) (m:=t) 0
    rw [position]
    by_cases h₀ : i = 0
    · have hdone := Runs.finish down hz.1 hg.1 (by rw [hg.2,hz.2];omega) (by decide) (by decide)
      rw [ite_eq_left h₀]
      exact ⟨t,hdone.weaken (by omega),Quiet.refl _,(register h.offset).add (half_term h.size)⟩
    have hp : (E.lit 0).val I t < (reg 5).val I t := by rw [hz.2,hg.2];omega
    rw [ite_eq_right h₀]
    by_cases h₁ : i ≤ k/2
    · obtain ⟨v,hv,hr,hq⟩ := lower_spec h (by omega) h₁ hb I
      obtain ⟨u,hu,hq',hu'⟩ := ih hr (by omega) (by omega) (by omega)
      have hall := Runs.cont hz.1 hg.1 hp (by decide) (by decide) hv hu
      rw [ite_eq_left h₁]
      exact ⟨_,hall.weaken (by omega),hq.trans hq',hu'⟩
    · obtain ⟨v,hv,hr,hq⟩ := upper_spec h hi h₁ hb I
      obtain ⟨u,hu,hq',hu'⟩ := ih hr (by omega) (by omega) (by omega)
      have hall := Runs.cont hz.1 hg.1 hp (by decide) (by decide) hv hu
      rw [ite_eq_right h₁]
      exact ⟨_,hall.weaken (by omega),hq.trans hq',hu'.eq (Nat.add_assoc _ _ _)⟩

end DSA.RAM.UnitHeap
