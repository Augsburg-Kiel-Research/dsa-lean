/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireUnitPosition
public import DSA.Hardness.WirePieces
public import DSA.Hardness.WirePlacedFillSplit

@[expose] public section

namespace DSA.Hardness.Wire
open Finset


/-!
## A certificate on the decoded list

There is one binary numerator per piece in input order. For
bisection, the job list and the claimed height are both expressed
in half-units. The supplied addresses actually attain the peak.
-/

structure Certificate (K : ℕ) (s : List Job) (b : List ℕ) : Prop where
  length : b.length = s.length
  proper : Proper s
  peak : (read s proper).peak = K
  optimal : (read s proper).Optimal (fun i => (b.getD i.val 0 : ℝ)) K

variable {J : Type} [Fintype J] {P : Prefix J} {K c : ℕ} {u : List (Job × ℕ)} {y : J → ℕ}

theorem Prints.certificate (h : Prints (fun j => (job P j,y j)) u)
    (hp : P.Packed y K) (hk : P.input.peak = K) :
    Certificate K (u.map Prod.fst) (u.map Prod.snd) := by
  have p := h.map Prod.fst
  have peak := (p.peak p.proper).trans hk
  obtain ⟨e,he⟩ := h.index
  let r := (finCongr (List.length_map (f := Prod.fst) (as := u))).trans e
  have eq (i : Fin (u.map Prod.fst).length) :
      ((u.map Prod.fst).get i,(u.map Prod.snd).getD i.val 0) = (job P (r i),y (r i)) := by
    have low : i.val < u.length := by simpa using i.isLt
    change _ = (job P (e ⟨i.val,low⟩),y (e ⟨i.val,low⟩))
    rw [← he]
    simp [List.getD_eq_getElem?_getD,low]
  have addr (i : Fin (u.map Prod.fst).length) :
      (u.map Prod.snd).getD i.val 0 = y (r i) := congrArg Prod.snd (eq i)
  have req (i : Fin (u.map Prod.fst).length) :
      (u.map Prod.fst).get i = job P (r i) := congrArg Prod.fst (eq i)
  refine ⟨by simp,p.proper,peak,⟨hp.nonneg,?_,?_,?_⟩,?_⟩
  · intro i
    positivity
  · intro i
    simp only [read,req,addr,job]
    exact hp.top (r i)
  · intro i j ne meet
    simp only [read,req,addr,job]
    exact hp.sep _ _ (r.injective.ne ne) (by
      simpa only [Instance.Meet,read,req,job,Prefix.input] using meet)
  · rintro T ⟨_,fit⟩
    have bound := fit.peak_le
    rwa [peak,Rat.cast_natCast] at bound

theorem halfUnits_peak (P : Prefix J) (c : ℕ) :
    (P.halfUnits c).input.peak = 2*P.input.peak := by
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    rw [P.halfUnits_load]
    exact mul_le_mul_of_nonneg_left (P.input.load_le_peak t) (by norm_num)
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    apply Instance.peak_le
    intro t
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2),mul_comm,← P.halfUnits_load c]
    exact Instance.load_le_peak _ _

end DSA.Hardness.Wire
