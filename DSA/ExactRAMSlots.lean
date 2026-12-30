/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMEvents

@[expose] public section

namespace DSA.RAM.Exact

open Finset

abbrev Line := ℕ → ℕ × ℕ
abbrev Edit := ℕ × ℕ × ℕ

/-- Last occurrence of the desired label among the first j entries,
with K as initial value. -/
def target (K : ℕ) (g : Line) (v : ℕ) : ℕ → ℕ
  | 0 => K
  | j+1 => if (g j).1 = v then j else target K g v j

def patch (K : ℕ) (g : Line) (a : Edit) : Line :=
  Function.update g (target K g a.1 K) a.2

structure Stream where
  K : ℕ
  N : ℕ
  change : ℕ → Edit

namespace Stream

def line (u : Stream) : ℕ → Line
  | 0 => fun _ => (0,0)
  | r+1 => patch u.K (line u r) (u.change r)

def rows (u : Stream) : Rows :=
  ⟨u.K,u.N,fun r j => (u.line r j).1,fun r j => (u.line r j).2⟩

end Stream

variable {K j k r n i v : ℕ} {g : Line}

theorem target_le (hj : j ≤ K) : target K g v j ≤ K := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [target]
    split <;> omega

theorem target_ok (h : ∃ k < j, (g k).1 = v) :
    target K g v j < j ∧ (g (target K g v j)).1 = v := by
  induction j with
  | zero => simp at h
  | succ j ih =>
    rw [target]
    split
    · exact ⟨by omega,by assumption⟩
    rename_i hn
    obtain ⟨k,hk,hv⟩ := h
    have hu : k ≠ j := by rintro rfl;contradiction
    obtain ⟨h₁,h₂⟩ := ih ⟨k,by omega,hv⟩
    exact ⟨by omega,h₂⟩

namespace Events

variable {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}

def edit (h : Fin n → ℕ) (a : Fin n × Bool) : Edit :=
  if a.2 then (0,a.1.val+1,h a.1) else (a.1.val+1,0,0)

def source (e : Events n) (h : Fin n → ℕ) (K : ℕ) : Stream :=
  ⟨K,2*n,fun r => if hr : r < 2*n then edit h (e ⟨r,hr⟩) else (0,0,0)⟩

structure Accurate (e : Events n) (h : Fin n → ℕ) (K r : ℕ) (g : Line) : Prop where
  legal : ∀ j < K, (g j).1 ≠ 0 → ∃ i : Fin n, g j = (i.val+1,h i)
  once : ∀ j < K, ∀ k < K, (g j).1 ≠ 0 → (g j).1 = (g k).1 → j = k
  live : ∀ i, e.Live r i ↔ ∃ j < K, (g j).1 = i.val+1

theorem Accurate.vacant (a : Accurate e h K r g) (u : Sorted e X) (hi : X.Integral h)
    (hk : X.peak ≤ K) {i : Fin n} {hr : r < 2*n} (he : e ⟨r,hr⟩ = (i,true)) :
    ∃ j < K, (g j).1 = 0 := by
  by_contra! hne
  let keys := (range K).image (fun j => (g j).1)
  have hc : keys.card = K := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro j hj l hl heq
    exact a.once _ (mem_range.mp hj) _ (mem_range.mp hl) (hne _ (mem_range.mp hj)) heq
  obtain ⟨hn,hh⟩ := u.arrival he
  have hs : keys ⊂ (active e (r+1)).image (fun i => i.val+1) := by
    constructor
    · intro l hl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
      have ht := mem_range.mp hj
      obtain ⟨i',hv⟩ := a.legal _ ht (hne _ ht)
      have hi' : (g j).1 = i'.val+1 := by rw [hv]
      exact mem_image.mpr ⟨i',mem.mpr ((hh i').mpr
        (.inr ((a.live _).mpr ⟨_,ht,hi'⟩))),hi'.symm⟩
    intro ht
    have hi' := ht (mem_image.mpr ⟨i,mem.mpr ((hh i).mpr (.inl rfl)),rfl⟩)
    obtain ⟨j,hj,hv⟩ := mem_image.mp hi'
    exact hn ((a.live _).mpr ⟨j,mem_range.mp hj,hv⟩)
  have := (card_lt_card hs).trans_le (card_image_le.trans (u.load hi hk hr))
  omega

theorem Accurate.replace (a : Accurate e h K r g) (hd : j < K) {v : ℕ × ℕ}
    (hu : v.1 ≠ 0 → ∃ i : Fin n, v = (i.val+1,h i) ∧ ¬ e.Live r i)
    (hl : ∀ i : Fin n, e.Live (r+1) i ↔ v.1 = i.val+1 ∨
      (e.Live r i ∧ (g j).1 ≠ i.val+1)) :
    Accurate e h K (r+1) (Function.update g j v) := by
  have hz (k : ℕ) (hk : k < K) (hp : v.1 ≠ 0) : v.1 ≠ (g k).1 := by
    obtain ⟨i,he,hn⟩ := hu hp
    intro ht
    rw [he] at ht
    exact hn ((a.live _).mpr ⟨k,hk,ht.symm⟩)
  constructor
  · intro k hk
    by_cases h : k = j
    · subst k; rw [Function.update_self]
      intro h
      obtain ⟨i,hi,_⟩ := hu h
      exact ⟨_,hi⟩
    rw [Function.update_of_ne h]
    exact a.legal k hk
  · intro k hk l hl
    by_cases h : k = j
    · subst k; by_cases h' : l = j
      · exact fun _ _ => h'.symm
      rw [Function.update_self,Function.update_of_ne h']
      exact fun hp ht => (hz l hl hp ht).elim
    rw [Function.update_of_ne h]
    by_cases h' : l = j
    · subst l; rw [Function.update_self]
      exact fun hp ht => (hz k hk (ht ▸ hp) ht.symm).elim
    rw [Function.update_of_ne h']
    exact a.once k hk l hl
  intro i
  rw [hl]
  constructor
  · rintro (he | ⟨hi,hn⟩)
    · exact ⟨j,hd,by rw [Function.update_self];exact he⟩
    obtain ⟨k,hk,hv⟩ := (a.live _).mp hi
    have hu : k ≠ j := by rintro rfl; contradiction
    exact ⟨k,hk,by rw [Function.update_of_ne hu,hv]⟩
  rintro ⟨k,hk,hv⟩
  by_cases hh : k = j
  · subst k; rw [Function.update_self] at hv; exact .inl hv
  rw [Function.update_of_ne hh] at hv
  exact .inr ⟨(a.live _).mpr ⟨k,hk,hv⟩,fun hg =>
    hh (a.once k hk j hd (by omega) (hv.trans hg.symm))⟩

end Events

end DSA.RAM.Exact
