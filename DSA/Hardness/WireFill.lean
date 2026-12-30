/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQuery
public import DSA.Hardness.FillerPlace

@[expose] public section

/-!
# Printing unit requests on underfull slots

A prospective filler is indexed by a slot and a number below the
peak. Keep it exactly when the number is below the missing load.
The output retains the original list as an initial segment.
-/

namespace DSA.Hardness.Wire
open Finset Triples

def mass (s : List Job) (t : ℕ) : ℕ :=
  (s.map (fun j => if j.1 ≤ t ∧ t < j.2.1 then j.2.2 else 0)).sum

def fill (K N : ℕ) (s : List Job) : List Job :=
  s ++ (((List.range N).product (List.range K)).filter
    (fun z => decide (z.2 < K - mass s z.1))).map (fun z => (z.1,z.1+1,1))

variable {J : Type} [Fintype J] {P : Prefix J} {s : List Job} {K : ℕ}

theorem Prints.mass (h : Prints (job P) s) (t : ℕ) :
    Wire.mass s t = ∑ j ∈ P.input.live t, P.height j := by
  classical
  obtain ⟨l,d,m,rfl⟩ := h
  have full : l.toFinset = univ := by ext; simp [m]
  rw [Wire.mass,List.map_map,← List.sum_toFinset _ d,full,Instance.live,sum_filter]
  apply sum_congr rfl
  intro i _
  simp [job, Prefix.Active]
  rfl

theorem Prints.load (h : Prints (job P) s) (hs : Proper s) (t : ℚ) :
    (read s hs).load t = P.input.load t := by
  obtain ⟨e,he⟩ := h.index
  unfold Instance.load Instance.live
  rw [sum_filter,sum_filter]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp only [read,he,job,Prefix.input,Instance.Active]
  congr 1

private def extraIndex (P : Prefix J) (K : ℕ) :
    {z : Fin (P.T+1) × Fin K // z.2.val < P.extraCount K z.1.val} ≃ P.Extra K where
  toFun z := ⟨z.val.1,z.val.2.val,z.property⟩
  invFun z := ⟨(z.1,⟨z.2.val,z.2.isLt.trans_le (Nat.sub_le _ _)⟩),z.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Prints.fill (h : Prints (job P) s) (K : ℕ) :
    Prints (job (P.fill K)) (Wire.fill K (P.T+1) s) := by
  let keep := fun z : ℕ × ℕ => decide (z.2 < K - Wire.mass s z.1)
  let ok := fun z : Fin (P.T+1) × Fin K => z.2.val < P.extraCount K z.1.val
  have grid := (Prints.range (P.T+1)).product (Prints.range K)
  have good := grid.select keep ok (fun z => by simp [keep,ok,h.mass,Prefix.extraCount])
  have extra : Prints (fun j : P.Extra K => (j.1.val,j.1.val+1,1))
      ((((List.range (P.T+1)).product (List.range K)).filter keep).map
        (fun z => (z.1,z.1+1,1))) :=
    (good.map (fun z => (z.1,z.1+1,1))).equiv (extraIndex P K) (fun _ => rfl)
  refine (h.append extra).congr ?_
  rintro (j|j) <;> rfl

theorem Prints.length_eq {α : Type} {f : J → α} {l : List α}
    (h : Prints f l) : l.length = Fintype.card J := by
  obtain ⟨e,_⟩ := h.index
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr e)

theorem Prints.fill_length (h : Prints (job P) s) (K : ℕ) :
    (Wire.fill K (P.T+1) s).length = s.length + Fintype.card (P.Extra K) := by
  rw [(h.fill K).length_eq,h.length_eq,P.fill_card]

theorem Prints.fill_feasible (h : Prints (job P) s) (hk : P.input.peak = K)
    (hs : Proper (Wire.fill K (P.T+1) s)) (H : ℝ) :
    (read _ hs).Feasible H ↔ P.input.Feasible H :=
  ((h.fill K).feasible hs H).trans (P.fill_feasible_iff K hk H)

theorem Prints.fill_load (h : Prints (job P) s) (hk : P.input.peak = K)
    (hs : Proper (Wire.fill K (P.T+1) s)) {t : ℚ}
    (ht : 0 ≤ t) (he : t < ((P.T+1 : ℕ) : ℚ)) :
    (read _ hs).load t = K :=
  ((h.fill K).load hs t).trans (P.fill_load_rat K hk ht he)

theorem Prints.fill_peak (h : Prints (job P) s) (hk : P.input.peak = K)
    (hs : Proper (Wire.fill K (P.T+1) s)) : (read _ hs).peak = K :=
  ((h.fill K).peak hs).trans (P.fill_peak K hk)

theorem Prints.fill_bound (h : Prints (job P) s) (sz : SizeBound P K) :
    (Wire.fill K (P.T+1) s).length ≤ K + K^2 := by
  rw [h.fill_length,h.length_eq,sq]
  refine Nat.add_le_add sz.jobs ?_
  rw [P.extra_card]
  have le (i : ℕ) : P.extraCount K i ≤ K := Nat.sub_le _ _
  refine (sum_le_sum (g := fun _ => K) (fun i _ => le i)).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ sz.horizon

end DSA.Hardness.Wire
