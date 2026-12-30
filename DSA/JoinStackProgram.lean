/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSparseLayout
public import DSA.JoinOneSlot

@[expose] public section

/-!
# Computing central addresses

Represent the primary sorting key by a rational. Comparing all pairs
and adding heights of predecessors computes the addresses directly,
without enumerating the possible bucket numbers.
-/

namespace DSA.Join.Pivot.Sparse
open Machine Finset
open Machine.Boxing (Item item)
open scoped Classical

def active (t : ℚ) (i : Item) := decide (i.1.1 ≤ t) && decide (t < i.1.2.1)

def before (p q : Cell) :=
  decide (q.2 < p.2) || (decide (q.2 = p.2) &&
    (decide (q.1.1.2.1 < p.1.1.2.1) || (decide (q.1.1.2.1 = p.1.1.2.1) &&
      (decide (q.1.1.1 < p.1.1.1) || (decide (q.1.1.1 = p.1.1.1) &&
        decide (q.1.2 < p.1.2))))))

def arrange (cs : Table) :=
  cs.map fun p => (p.1,((cs.filter (before p)).map fun q => q.1.1.2.2).sum)

def initial (t : ℚ) (xs : List Item) :=
  arrange ((xs.filter (active t)).map fun i => (i,i.1.1))

def group (w : ℚ) (p : Cell) : ℚ :=
  (↑(2*⌊p.2/w⌋₊ + if w < p.1.1.2.2 then 1 else 0 : ℕ) : ℚ)

def center (t w : ℚ) (xs : List Item) :=
  arrange ((initial t xs).map fun p => (p.1,group w p))

variable {ι γ : Type} [Fintype ι] [Naming ι] [LinearOrder γ] {X : Instance ι}
    {t w : ℚ} {tag : ι → γ} {f : γ → ℚ} {xs : List ι}

def cells (X : Instance ι) (y : ι → ℚ) (xs : List ι) :=
  xs.map fun i => (item X Naming.label i,y i)

noncomputable def middle (X : Instance ι) (t : ℚ) (xs : List ι) :=
  xs.filter fun i => decide (i ∈ X.live t)

omit [Naming ι] in
theorem middle_eq (h : Complete xs) : (middle X t xs).toFinset = X.live t := by
  ext i
  simp [middle,h.2]

theorem cells_stored (h : Complete xs) (y : ι → ℚ) :
    Stored X Naming.label (X.live t) y (cells X y (middle X t xs)) := by
  intro p
  conv_rhs => rw [← middle_eq h]
  simp [cells,eq_comm]

omit [Fintype ι] in
theorem before_eq (hf : StrictMono f) (i j : ι) :
    before (item X Naming.label i, f (tag i)) (item X Naming.label j, f (tag j)) ↔
      rank X tag j < rank X tag i := by
  simp [before,Machine.Boxing.item,rank,Prod.Lex.toLex_lt_toLex,hf.lt_iff_lt,hf.injective.eq_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl (or_congr decide_eq_true_iff
    (and_congr decide_eq_true_iff (or_congr decide_eq_true_iff
      (and_congr decide_eq_true_iff decide_eq_true_iff)))))

theorem arrange_spec (hf : StrictMono f) (hx : Complete xs) :
    arrange (cells X (f ∘ tag) (middle X t xs)) =
      cells X (position X t tag) (middle X t xs) := by
  rw [arrange,cells,cells,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,Prod.mk.injEq,true_and]
  have hn : (middle X t xs).Nodup := hx.1.filter _
  rw [List.filter_map,List.map_map,← List.sum_toFinset _
    (hn.filter _),List.toFinset_filter,middle_eq hx]
  unfold position addr mass lower
  apply sum_congr _ (fun j _ => rfl)
  ext j
  simp only [mem_filter,Function.comp_apply,before_eq hf]

theorem initial_spec (h : Complete xs) :
    initial t (xs.map (item X Naming.label)) =
      cells X (old X t) (middle X t xs) := by
  apply Eq.trans _ (arrange_spec (t := t) (X := X) (tag := X.start) strictMono_id h)
  rw [initial,List.filter_map,List.map_map,cells,middle]
  congr 2
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,X.mem_live]
  unfold active Function.comp
  simp [item,Instance.Active]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem center_spec (h : Complete xs) :
    Stored X Naming.label (X.live t) (position X t (bucket X t w))
      (center t w (xs.map (item X Naming.label))) := by
  rw [center,initial_spec h]
  have he : ((cells X (old X t) (middle X t xs)).map fun p => (p.1,group w p)) =
      cells X ((Nat.cast : ℕ → ℚ) ∘ bucket X t w) (middle X t xs) := by
    rw [cells,cells,List.map_map]
    rfl
  rw [he,arrange_spec Nat.strictMono_cast h]
  exact cells_stored h _

def straight (b : ℚ) : Grid := (b,0,0)

variable {b c H D : ℚ} {r : Bool} {y : ι → ℚ}

omit [Naming ι] in
theorem covered_support (hb : 0 < b) (he : ∀ i ∈ side X t r, X.height i = b)
    (hh : X.peak + D + b ≤ H)
    (hf : ∀ i ∈ side X t r, Cover X y (present X (X.live t) (sample X r i)) b D) :
    Support X t H y r (straight b) := by
  obtain ⟨A,ha⟩ := covered_palette hb he hh hf
  exact ⟨hb,le_rfl,he,A,by ext k; simp [ha,straight,floorAt]; exact ite_self _⟩

theorem standard_plan (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) (hu : X.peak*c ≤ w^2)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c)
    (hh : X.peak+4*w+5*max b c ≤ H) (hx : Complete xs) :
    ∃ z : ι → ℚ, plan (straight b) (straight c) t H
      (center t w (xs.map (item X Naming.label))) (xs.map (item X Naming.label)) = xs.map z ∧
      X.Fits (fun i => (z i : ℝ)) H := by
  refine plan_spec ?_ ?_ (center_spec hx) (stack (rank_inj _ _) ?_ _) hx
  · exact covered_support hb hl (D := 2*w+2*b) (by linarith [le_max_left b c])
      (fun i hi => left_cover X hb hw ((last_lt X i).le.trans (left.mp hi)))
  · exact covered_support hc hr (D := (range (count X w)).card*(2*c))
      (by linarith [count_bound X hw hc hu,le_max_right b c])
      (fun i hi => groups_cover hc (Or.inl (right.mp hi).le) _ (bucket_bound hw))
  · linarith [le_max_left b c]

end DSA.Join.Pivot.Sparse
