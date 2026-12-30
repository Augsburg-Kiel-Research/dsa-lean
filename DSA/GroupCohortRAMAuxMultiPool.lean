/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiLists

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Box
variable {B W i j k : ℕ} {D : Data B W}
    {xs ys zs : List ℕ} {u : ℚ} {t : ℚ}

structure Pool (W : ℕ) where
  deck : Deck W
  host : ℕ → ℕ
  num : ℕ → ℕ
  den : ℕ → ℕ

def Pool.addr (P : Pool W) (L : ℚ) (i : ℕ) := P.num i * L / P.den i

def Data.maxDen (D : Data B W) := D.stride (4*D.p)

/-- Host n is the sentinel for an original job not yet processed.
Addresses inside groups are fractions of the final common height L. -/
structure Sound (D : Data B W) (P : Pool W) (xs : List ℕ) (u : ℚ) : Prop where
  place : Place D.X P.deck.X xs (List.range P.deck.size) u P.host (P.addr D.L)
  size : P.deck.size ≤ xs.length
  missing : ∀ i < D.n, i ∉ xs → P.host i = D.n ∧ P.num i = 0 ∧ P.den i = 0
  denom : ∀ i ∈ xs, 0 < P.den i ∧ P.den i ≤ D.maxDen
  level : u ≤ D.L

structure Column (D : Data B W) (k j : ℕ) (P : Pool W) : Prop extends
    Sound D P (D.current k j) (D.capAt k j) where
  constant : ∀ i ∈ D.current k j, P.den i = D.stride k
  bound : ∀ t, amp D.p j * P.deck.bill (D.capAt k j) t ≤
    D.mult * amount D.X (D.current k j) t + slack D.p D.H j

structure Done (D : Data B W) (k : ℕ) (P : Pool W) : Prop extends
    Sound D P (D.past k) D.L where
  bound : ∀ t, P.deck.bill D.L t ≤
    D.mult * amount D.X (D.past k) t + ((k-2*D.p:ℕ):ℚ)*slack D.p D.H 0

variable {P A : Pool W}

theorem Sound.index (h : Sound D P xs u) (hi : i ∈ xs) :
    P.host i < P.deck.size := List.mem_range.mp (h.place.index _ hi)

theorem Sound.num (h : Sound D P xs u) (hi : i ∈ xs) : P.num i ≤ P.den i := by
  have he := (le_add_of_nonneg_right (D.X.pos i).le).trans ((h.place.top _ hi).trans h.level)
  have hh : (0:ℚ) < P.den i := by exact_mod_cast (h.denom i hi).1
  rw [Pool.addr,div_le_iff₀ hh,mul_comm D.L] at he
  exact_mod_cast (mul_le_mul_iff_left₀ D.Lpos).mp he

theorem Sound.all (h : Sound D P xs u) (hx : xs.length ≤ D.n) (hi : i < D.n) :
    P.host i ≤ D.n ∧ P.num i ≤ D.maxDen ∧ P.den i ≤ D.maxDen := by
  by_cases hm : i ∈ xs
  · have hd := (h.denom _ hm).2
    exact ⟨(h.index hm).le.trans (h.size.trans hx),(h.num hm).trans hd,hd⟩
  · obtain ⟨he,hf,hg⟩ := h.missing _ hi hm
    simp [he,hf,hg]

def Data.empty (D : Data B W) : Pool W :=
  ⟨⟨0,D.X,D.l,D.r,D.ranked,by simp⟩,fun _ => D.n,fun _ => 0,fun _ => 0⟩

theorem Data.empty_sound (D : Data B W) (hu : u ≤ D.L) : Sound D D.empty [] u :=
  ⟨⟨by simp,by simp,by simp,by simp,by simp⟩,le_rfl,by simp [empty],by simp,hu⟩

theorem Data.empty_column (D : Data B W) (hk : 0 < k) : Column D k D.J D.empty := by
  constructor
  · rw [D.current_empty];exact D.empty_sound (D.cap_lim hk _)
  · simp [D.current_empty]
  · intro t
    simpa [D.current_empty,amount,empty,Deck.bill,costAt] using slack_nonneg D.Hpos.le D.p D.J

theorem Data.empty_done (D : Data B W) : Done D (2*D.p) D.empty := by
  constructor
  · rw [D.past_empty];exact D.empty_sound le_rfl
  · simp [D.past_empty,amount,empty,Deck.bill,costAt]

def Pool.combine (n : ℕ) (A P : Pool W) : Pool W where
  deck := A.deck.add P.deck
  host i := if P.host i < n then A.deck.size + P.host i else A.host i
  num i := if P.host i < n then P.num i else A.num i
  den i := if P.host i < n then P.den i else A.den i

theorem Done.add (ha : Done D k A) (hp : Column D k 0 P) (hk : 2*D.p ≤ k) :
    Done D (k+1) (Pool.combine D.n A P) := by
  have left (i) (hi : i ∈ D.past k) : P.host i = D.n := by
    obtain ⟨hn,hc⟩ := D.mem_past.mp hi
    exact (hp.missing _ hn (fun he => hc.ne (D.mem_current.mp he).2.1)).1
  have right (i) (hi : i ∈ D.current k 0) : P.host i < D.n :=
    (hp.toSound.index hi).trans_le (hp.size.trans (D.current_le k 0))
  have hs := D.past_split k
  refine ⟨⟨?_,?_,?_,?_,le_rfl⟩,?_⟩
  · have h := Place.add (A:=A.deck) (C:=P.deck) ha.place hp.place hs
      (f':=(Pool.combine D.n A P).host) (a':=(Pool.combine D.n A P).addr D.L)
      (fun i hi => by simp [Pool.combine,Pool.addr,left i hi])
      (fun i hi => by simp [Pool.combine,Pool.addr,right i hi])
    change Place D.X (A.deck.add P.deck).X _ (List.range (A.deck.size+P.deck.size)) _ _ _
    rw [List.range_add]
    exact h
  · rw [← hs.length_eq,List.length_append]
    exact Nat.add_le_add ha.size hp.size
  · intro i hi hm
    have hu := mt hs.mem_iff.mp hm
    rw [List.mem_append,not_or] at hu
    obtain ⟨he,hf,hg⟩ := ha.missing i hi hu.1
    simp [Pool.combine,(hp.missing i hi hu.2).1,he,hf,hg]
  · intro i hi
    rcases List.mem_append.mp (hs.mem_iff.mpr hi) with hi|hi
    · simpa [Pool.combine,left i hi] using ha.denom i hi
    · simpa [Pool.combine,right i hi] using hp.denom i hi
  · intro t
    have hh := hp.bound t
    rw [show amp D.p 0 = 1 by simp [amp],one_mul,Data.capAt] at hh
    rw [Pool.combine,Deck.bill_add,amount_split D.X hs,show k+1-2*D.p = k-2*D.p+1 by omega]
    push_cast
    linarith [ha.bound t]

theorem Done.finish (h : Done D (4*D.p) P) {row : ℕ → ℕ}
    (hc : Coloring P.deck.X P.deck.size row) :
    Inside D.X ((1+D.τ)*D.τ^18) (List.range D.n) (above D.L P.host row (P.addr D.L)) := by
  rw [← D.past_full]
  apply h.place.finish D.Lpos hc
  intro t
  have hh := h.bound t
  rw [D.past_full,show 4*D.p-2*D.p = 2*D.p by omega] at hh
  push_cast at hh
  exact hh.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (D.load t)
    (show 0 ≤ D.mult by unfold Data.mult;positivity)) _).trans D.room)

end DSA.RAM.UnitHeap.Multi
