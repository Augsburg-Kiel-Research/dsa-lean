/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMSlots

@[expose] public section

namespace DSA.RAM.Exact

namespace Events

variable {n K r : ℕ} {X : Instance (Fin n)} {h : Fin n → ℕ} {e : Events n}

theorem Sorted.line (u : e.Sorted X) (hi : X.Integral h) (hk : X.peak ≤ K) (hr : r ≤ 2*n) :
    Accurate e h K r ((e.source h K).line r) := by
  induction r with
  | zero =>
    constructor
    · simp [Stream.line]
    · simp [Stream.line]
    · simp [Stream.line,Live]
  | succ r ih =>
    have a := ih (by omega)
    rw [Stream.line,patch]
    let g := (e.source h K).line r
    have hc : (e.source h K).change r = edit h (e ⟨r,hr⟩) := by
      simp only [source,dite_eq_left (show r < 2*n from hr)]
    rw [hc]
    obtain ⟨i,b,he⟩ : ∃ i b, e ⟨r,hr⟩ = (i,b) := ⟨_,_,rfl⟩
    rw [he]
    cases b
    · obtain ⟨hl,hd⟩ := u.departure he
      obtain ⟨hj,hv⟩ := target_ok (K := K) ((a.live _).mp hl)
      change Accurate e h K _ (Function.update g (target K g (i.val+1) K) (0,0))
      refine a.replace hj (by simp) ?_
      intro j
      rw [hd]
      change _ ↔ 0 = j.val+1 ∨ (Live e r j ∧ (g _).1 ≠ _)
      change (g _).1 = _ at hv
      rw [hv]
      simp [Fin.val_inj,ne_comm,and_comm]
    · obtain ⟨hl,hd⟩ := u.arrival he
      obtain ⟨hj,hv⟩ := target_ok (K := K) (a.vacant u hi hk he)
      change Accurate e h K _ (Function.update g (target K g 0 K) (i.val+1,h i))
      refine a.replace hj (fun _ => ⟨i,rfl,hl⟩) ?_
      intro j
      rw [hd]
      change _ ↔ i.val+1 = j.val+1 ∨ (Live e r j ∧ (g _).1 ≠ _)
      change (g _).1 = _ at hv
      rw [hv]
      simp [Fin.val_inj,eq_comm]

theorem Sorted.layout (u : e.Sorted X) (hi : X.Integral h) (hk : X.peak ≤ K) :
    (e.source h K).rows.Layout X h := by
  let R := (e.source h K).rows
  have hh (r : ℕ) (hr : r ≤ R.N) (i : Fin n) : e.Live r i ↔ R.Here i r :=
    (u.line hi hk hr).live i
  refine ⟨hk,hi,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro r hr j hj hn
    obtain ⟨i,he⟩ := (u.line hi hk hr).legal _ hj hn
    exact ⟨i,hj,congrArg Prod.fst he⟩
  · intro r hr i j hj
    obtain ⟨l,he⟩ := (u.line hi hk hr).legal _ hj.1 hj.ne
    have hl : R.At l r j := ⟨hj.1,congrArg Prod.fst he⟩
    rw [hj.inj hl]
    exact congrArg Prod.snd he
  · intro r hr i j k hj hl
    exact (u.line hi hk hr).once _ hj.1 _ hl.1 hj.ne (hj.2.trans hl.2.symm)
  · intro i
    exact ⟨_,rank_lt e i true,(hh _ (rank_lt e i true) i).mp (u.start i)⟩
  · intro i a b c hab hbc hc ha he
    have h₁ := (hh _ (hab.trans (hbc.trans hc)) i).mpr ha
    have h₂ := (hh _ hc i).mpr he
    exact (hh _ (hbc.trans hc) i).mp ⟨h₁.1.trans_le hab,hbc.trans h₂.2⟩
  intro i j
  rw [u.meet]
  exact ⟨fun ⟨r,hr,a,b⟩ => ⟨r,hr,(hh _ hr _).mp a,(hh _ hr _).mp b⟩,
    fun ⟨r,hr,a,b⟩ => ⟨r,hr,(hh _ hr _).mpr a,(hh _ hr _).mpr b⟩⟩

end Events

end DSA.RAM.Exact
