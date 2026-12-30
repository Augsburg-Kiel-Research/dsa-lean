/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueAddress
public import DSA.Bounds

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The packing and optimum bounds imply nonemptiness without adding
any dummy requests. If the catalog were empty, the reserved strip
would itself accommodate the original peak. -/

variable {n d : ℕ} {X : Instance (Fin n)} {C α : ℝ} {y : Index (task X d) → ℚ}

def bottoms (X : Instance (Fin n)) (d : ℕ) (y : Index (task X d) → ℚ) (u : Fin n) :=
  address (task X d) (List.ofFn y) (raw X u)

theorem recover_eq (X : Instance (Fin n)) (d : ℕ) (y : Index (task X d) → ℚ) :
    recover (task X d) (List.ofFn y) = List.ofFn (bottoms X d y) := by
  rw [recover,data_eq,List.map_map,List.finRange,List.map_ofFn]
  rfl

theorem Ready.fits (h : Ready (task X d)) (hy : h.output.Fits (fun u => (y u : ℝ)) C) :
    X.Fits (fun i => (bottoms X d y i : ℝ)) (C + total (task X d)) := by
  have hh : (0 : ℝ) ≤ total (task X d) := by exact_mod_cast h.total_nonneg
  refine ⟨add_nonneg hy.nonneg hh,?_,?_,?_⟩
  · intro i
    exact_mod_cast (h.address_bounds hy (raw_mem X i)).1
  · intro i
    apply le_trans _ (add_le_add_left (h.base_le hy) (total (task X d) : ℝ))
    exact_mod_cast (h.address_bounds hy (raw_mem X i)).2
  intro i j hn ht
  exact_mod_cast h.address_sep hy (raw_mem X i) (raw_mem X j) ((raw_inj X).ne hn) ht

theorem Ready.total_le (h : Ready (task X d)) :
    (total (task X d) : ℝ) ≤ X.peak / (16 * (d : ℝ)) := by
  have hh := h.total_bound
  change _ ≤ Machine.peak (Machine.rows X) / (16*d) at hh
  rw [peak_eq] at hh
  exact_mod_cast hh

theorem Ready.positive [Nonempty (Fin n)] (h : Ready (task X d)) :
    0 < (build (task X d)).length := by
  by_contra hn
  have hem (u : Index (task X d)) : False := hn (Nat.zero_lt_of_lt u.isLt)
  have he : h.output.Fits (fun _ => ((0 : ℚ) : ℝ)) 0 :=
    ⟨le_rfl,fun u => (hem u).elim,fun u => (hem u).elim,fun u => (hem u).elim⟩
  have hh := (h.fits (y := fun _ => 0) he).peak_le
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from h.parameter)
  have hp : (0 : ℝ) < X.peak := by exact_mod_cast X.peak_pos
  rw [zero_add] at hh
  have hx := (le_div_iff₀ (by linarith : (0:ℝ) < 16 * d)).mp (hh.trans h.total_le)
  nlinarith

theorem Ready.transfer (h : Ready (task X d)) (ha : 1 ≤ α)
    (hy : h.output.Approx α (fun u => (y u : ℝ)) C) :
    X.Approx (α * (1 + 1 / (16 * (d : ℝ)))) (fun i => (bottoms X d y i : ℝ))
      (C + total (task X d)) := by
  refine ⟨h.fits hy.1,?_⟩
  intro H hf
  have hd : 0 < d := h.parameter
  have hb : (X.peak : ℝ) ≤ H := hf.choose_spec.peak_le
  have hg := h.total_le.trans (div_le_div_of_nonneg_right hb (by positivity))
  calc
    _ ≤ α * H + H / (16 * (d : ℝ)) := add_le_add (hy.2 _ (h.feasible hf)) hg
    _ ≤ α * H + α * (H / (16 * (d : ℝ))) := add_le_add_right
      (le_mul_of_one_le_left (div_nonneg hf.choose_spec.nonneg (by positivity)) ha) _
    _ = _ := by ring

end DSA.Queue.Global
