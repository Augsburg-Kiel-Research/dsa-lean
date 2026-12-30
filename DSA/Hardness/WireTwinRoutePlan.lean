/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinRouteList
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace DSA.Hardness.Wire
open Finset

namespace TwinRoute

def room (f : ℕ → ℕ × ℕ) (w : ℕ → ℕ) (x : ℕ) : Tag :=
  ((f (x/2)).1,decide (x%2 < w (x/2)))

def coord (q : ℕ) (f : ℕ → ℕ × ℕ) (x : ℕ) : Tag :=
  ((f (x/2)).2,decide (x/2 < q))

end TwinRoute

/-- The doubled room ID serving a given doubled coordinate ID. -/
def routeBack (m q : ℕ) (f : ℕ → ℕ → ℕ × ℕ) (w : ℕ → ℕ) (g x : ℕ) : ℕ :=
  TwinRoute.back (m*2) (TwinRoute.room (f g) w) (TwinRoute.coord q (f g)) x

namespace TwinRoute
variable {m q : ℕ} {v W : Fin 3 → Fin m → Fin q}
    {f : ℕ → ℕ → ℕ × ℕ} {w : ℕ → ℕ}

def marked (m : ℕ) (w : ℕ → ℕ) :=
  univ.filter (fun i : Fin m × Fin 2 => i.2.val < w i.1.val)

private theorem marked_count (hw : ∀ i : Fin m, w i.val ≤ 2)
    (hc : ∀ g x, (∑ i : Fin m, if v g i = x then w i.val else 0) = 2)
    (g : Fin 3) (x : Fin q) : ((marked m w).filter (fun i => v g i.1 = x)).card = 2 := by
  refine Eq.trans ?_ (hc g x)
  rw [marked,card_eq_sum_ones,sum_filter,sum_filter,Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  by_cases h : v g i = x
  · simp only [h,ite_true]
    rw [← sum_filter,← card_eq_sum_ones,Fin.card_filter_val_lt,min_eq_right (hw i)]
  · simp [h]

private theorem number (i : Fin m × Fin 2) :
    (finProdFinEquiv i).val = 2*i.1.val + i.2.val := Nat.add_comm _ _

private theorem tag_room (hf : Code.Agrees v W f) (w : ℕ → ℕ)
    (g : Fin 3) (i : Fin m × Fin 2) :
    room (f g.val) w (finProdFinEquiv i).val =
      ((v g i.1).val, decide (i ∈ marked m w)) := by
  rw [room,number,show (2*i.1.val+i.2.val)/2 = i.1.val by omega,
    show (2*i.1.val+i.2.val)%2 = i.2.val by omega,hf g i.1]
  simp [marked]

private theorem tag_coord (hf : Code.Agrees v W f) (g : Fin 3) (i : Fin m × Fin 2) :
    coord q (f g.val) (finProdFinEquiv i).val =
      ((W g i.1).val, decide (i.1.val < q)) := by
  rw [coord,number,show (2*i.1.val+i.2.val)/2 = i.1.val by omega,hf g i.1]

theorem phase (hq : q ≤ m) (hW : Lists v W) (hf : Code.Agrees v W f)
    (hw : ∀ i : Fin m, w i.val ≤ 2)
    (hc : ∀ g x, (∑ i : Fin m, if v g i = x then w i.val else 0) = 2)
    (g : Fin 3) :
    ∃ e : Equiv.Perm (Fin m × Fin 2),
      (∀ i, W g (e i).1 = v g i.1 ∧ ((e i).1.val < q ↔ i ∈ marked m w)) ∧
      ∀ i : Fin m × Fin 2, routeBack m q f w g.val (2*i.1.val+i.2.val) =
        2*(e.symm i).1.val + (e.symm i).2.val := by
  obtain ⟨p,hp⟩ := route (v g) (W g) hq (hW.start g) (hW.counts g) (marked m w)
    (marked_count hw hc g)
  have old (i : Fin m × Fin 2) :
      coord q (f g.val) (finProdFinEquiv (p i)).val =
        room (f g.val) w (finProdFinEquiv i).val := by
    rw [tag_coord hf,tag_room hf,(hp i).1]
    simp [(hp i).2]
  obtain ⟨e,lab,back⟩ := canonical finProdFinEquiv p old
  refine ⟨e,fun i => ?_,fun i => ?_⟩
  · have eq := lab i
    rw [tag_coord hf,tag_room hf] at eq
    exact ⟨Fin.ext (Prod.mk.inj eq).1, by simpa using (Prod.mk.inj eq).2⟩
  · simpa only [routeBack,number] using back i

end TwinRoute

theorem routeBack_spec {m q : ℕ} {v W : Fin 3 → Fin m → Fin q}
    {f : ℕ → ℕ → ℕ × ℕ} {w : ℕ → ℕ}
    (hq : q ≤ m) (hW : Lists v W) (hf : Code.Agrees v W f)
    (hw : ∀ i : Fin m, w i.val ≤ 2)
    (hc : ∀ g x, (∑ i : Fin m, if v g i = x then w i.val else 0) = 2) :
    ∃ p : Plan v W 2,
      (∀ i : Fin m × Fin 2, i ∈ p.marked ↔ i.2.val < w i.1.val) ∧
      ∀ g : Fin 3, ∀ i : Fin m × Fin 2, routeBack m q f w g.val (2*i.1.val+i.2.val) =
        2*((p.dest g).symm i).1.val + ((p.dest g).symm i).2.val := by
  choose e he using TwinRoute.phase hq hW hf hw hc
  refine ⟨⟨TwinRoute.marked m w,e,fun g i => ((he g).1 i).1,fun g i => ((he g).1 i).2⟩,
    ?_,fun g => (he g).2⟩
  intro i
  simp [TwinRoute.marked]

end DSA.Hardness.Wire
