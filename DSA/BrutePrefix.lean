/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepReadback
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace DSA.Brute
open Machine Machine.SweepTape

/-! The table before the last arrival.

The executable transition merges assignments by the key on requests
meeting a *future* arrival. The final merge can therefore discard all
but one solution. Just before the last arrival, every earlier request
on a common-slot instance is still in the key. We count the distinct
keys of the actual fold at this earlier event. -/

variable {n m : ℕ} (X : Instance (Fin n)) (G : Sweep.Layout (Fin n) m) (cap : ℕ)

def partialRun (s : Input) (k : ℕ) := (s.2.take k).foldl (step s.1) [[]]

def penultimate (s : Input) := partialRun s (s.2.length-1)

theorem events_length (xs : List (Fin n)) :
    (events X G cap xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [events,ih]

theorem events_cut (xs ys : List (Fin n)) :
    (events X G cap (xs ++ ys)).drop xs.length = events X G cap ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [events,ih]

theorem step_prefix (s : Input) (k : ℕ) (e : Event) (es : List Event)
    (h : s.2.drop k = e :: es) :
    partialRun s (k+1) = step s.1 (partialRun s k) e := by
  have he : s.2 = (s.2.take k) ++ (e :: es) := by rw [← h,List.take_append_drop]
  have hl : k ≤ s.2.length := le_of_not_gt fun h' => by
    rw [List.drop_eq_nil_of_le h'.le] at h
    contradiction
  have hh : s.2.take (k+1) = s.2.take k ++ [e] := by
    conv => lhs; rw [he,List.take_append]
    simp [List.length_take,hl]
  rw [partialRun,hh,List.foldl_append]
  rfl

variable {ids : List (Fin n)} {K pad : ℕ}

theorem simulate_prefix (hn : ids.Nodup) (hk : ∀ t, (X.live t).card ≤ K)
    (hp : (cap+1)^K ≤ pad)
    (seen rest : List (Fin n)) (hs : X.arrivals ids = seen.reverse ++ rest) :
    partialRun (program X G cap pad ids) seen.length =
      (Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
        cap seen rest).map (witness X G cap seen) := by
  induction seen generalizing rest with
  | nil => rfl
  | cons i seen ih =>
    have hs' : X.arrivals ids = seen.reverse ++ i :: rest := by simp [hs]
    have hi : i ∉ seen := by
      have hh := X.arrivals_nodup hn
      rw [hs'] at hh
      exact fun ha => (List.nodup_append.mp hh).2.2 i (List.mem_reverse.mpr ha) i (by simp) rfl
    have hh := (X.sweep_table_le (Sweep.starts_local X (G.rules X) cap) hn hs hk).trans hp
    have hd : (program X G cap pad ids).2.drop seen.length =
        (candidates X G cap i,rest.map (item X)) :: events X G cap rest := by
      change (events X G cap (X.arrivals ids)).drop seen.length = _
      rw [hs',← List.length_reverse (as := seen),events_cut,events]
    rw [List.length_cons,step_prefix _ _ _ _ hd,ih _ hs']
    exact step_eq X G cap pad i seen rest hi hh

theorem agree_except {α : Type} {x y : Equiv.Perm α} (z : α)
    (h : ∀ i, i ≠ z → x i = y i) : x = y := by
  have he : y (x.symm (y z)) = y z := by
    by_cases hz : x.symm (y z) = z
    · rw [hz]
    rw [← h _ hz,Equiv.apply_symm_apply]
  have ht := congrArg x (y.injective he)
  ext i
  by_cases hi : i = z
  · rw [hi]
    simpa using ht.symm
  exact h i hi

theorem accessible (hn : ids.Nodup) (hall : ∀ i, i ∈ ids)
    (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad)
    (x : Fin n → ℕ) (hx : G.Admissible X cap x)
    (seen : List (Fin n)) (j : Fin n) (hs : X.arrivals ids = seen.reverse ++ [j]) :
    ∃ w ∈ penultimate (program X G cap pad ids),
      key [item X j] w = Sweep.key (Sweep.touches X.Meet) seen [j] x := by
  have hp' : (X.arrivals ids).reverse = j :: seen := by simp [hs]
  have hn' : (j :: seen).Nodup := hp' ▸ List.nodup_reverse.mpr (X.arrivals_nodup hn)
  have hfull (i) : i ∈ j :: seen := hp' ▸ List.mem_reverse.mpr (X.mem_arrivals.mpr (hall i))
  have hf := (G.feasible_iff_admissible X cap x hn' hfull).mpr hx
  have hh := Sweep.starts_local X (G.rules X) cap
  obtain ⟨y,hy,he⟩ := Sweep.table_complete hh (List.nodup_cons.mp hn').2
    (hh.drop ((Sweep.checkStarts_iff X (G.rules X) cap).mpr hf)) [j]
  have hl : (program X G cap pad ids).2.length-1 = seen.length := by
    change (events X G cap (X.arrivals ids)).length-1 = _
    simp [events_length,hs]
  rw [penultimate,hl,simulate_prefix X G cap hn hk hp seen _ hs]
  exact ⟨_,List.mem_map_of_mem hy,(key_eq X G cap seen [j] y).trans he⟩


def states (s : Input) (j : Item) :=
  ((penultimate s).map (key [j])).toFinset

theorem states_le (s : Input) (j : Item) : (states s j).card ≤ (penultimate s).length := by
  simpa only [states,List.length_map] using List.toFinset_card_le
    (l := (penultimate s).map (key [j]))

theorem perm_count (hn : ids.Nodup) (hall : ∀ i, i ∈ ids)
    (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad)
    (hc : ∀ i j, X.Meet i j)
    (c : Fin n → ℕ) (hin : Function.Injective c)
    (hx : ∀ π : Equiv.Perm (Fin n), G.Admissible X cap (c ∘ π))
    (seen : List (Fin n)) (j : Fin n) (hs : X.arrivals ids = seen.reverse ++ [j]) :
    n.factorial ≤ (states (program X G cap pad ids) (item X j)).card := by
  let S := states (program X G cap pad ids) (item X j)
  let f (π : Equiv.Perm (Fin n)) := Sweep.key (Sweep.touches X.Meet) seen [j] (c ∘ π)
  have h (π) : f π ∈ S := by
    obtain ⟨w,hw,he⟩ := accessible X G cap hn hall hk hp _ (hx π) seen j hs
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,he⟩)
  have inj : Function.Injective f := by
    intro x y he
    apply agree_except j
    intro i hi
    have hh := X.mem_arrivals.mpr (hall i)
    rw [hs,List.mem_append,List.mem_reverse,List.mem_singleton] at hh
    exact hin (List.map_inj_left.mp he i (Sweep.mem_frontier.mpr
      ⟨hh.resolve_right hi,j,List.mem_singleton_self _,.inl (hc i j)⟩))
  have hh := Fintype.card_le_of_injective (fun π => (⟨f π,h π⟩ : ↥S))
    (fun _ _ he => inj (congrArg Subtype.val he))
  simpa only [Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] using hh

end DSA.Brute
