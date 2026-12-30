/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFacts
public import DSA.Hardness.WireRestricted
public import DSA.Hardness.HeightsEncoding

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-!
## The storage gap as a binary list of requests

This output carries neither an accuracy denominator nor a claimed
peak. The peak and all restrictions are properties of the printed
list itself, including when several jobs have identical fields.
-/

abbrev encStorage := encList encBinaryJob

structure Gap (c : ℝ) (Y : Prop) (s : List Job) (K : ℕ) : Prop where
  proper : Proper s
  peak : (read s proper).peak = K
  low : 2 ≤ K
  yes : Y → (read s proper).Feasible K
  no : ¬Y → ∀ H, (read s proper).Feasible H →
    (1+c/(Real.log K / Real.log 2))*K ≤ H

structure Shape (s : List Job) (K : ℕ) : Prop where
  count : 10*s.length ≤ K ∧ K ≤ 30*s.length
  slots : ∀ i, (s.get i).2.1 ≤ s.length
  distinct : (palette s).card ≤ 5*Nat.clog 2 K + 10
  small : ∀ j ∈ palette s, 16*Nat.clog 2 K ≤ j ∧ j*Nat.clog 2 K ≤ 39*K

theorem shape {m q ℓ L z K : ℕ} (p : Prefix.Scale m ℓ L z K) (v W : Fin 3 → Fin m → Fin q)
    {s : List Job} (h : Prints (job (p.reduction v W)) s) : Shape s K := by
  obtain ⟨e,he⟩ := h.index
  have eq := Fintype.card_congr e
  rw [Fintype.card_fin] at eq
  have c := p.peak_size v W
  obtain ⟨d,mn,_,mx⟩ := p.logarithmic v W
  refine ⟨by rw [eq]; exact c,?_,by rw [h.palette]; exact d,?_⟩
  · intro i
    rw [he]
    exact (p.entry_bounds v W (e i)).2.1.trans_eq eq.symm
  · rw [h.palette]
    intro j hj
    have le := (p.maximum v W).2 hj
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hj
    exact ⟨mn i,(Nat.mul_le_mul_right _ le).trans mx⟩

theorem shape_assemble {M V : ℕ} {F : Formula M V} {s : FormulaTable}
    (hs : Represents s F) (hm : 0 < M) : Shape (assemble M s) (Basic.peak M) :=
  shape (Basic.scale hm) (values (Basic.extra M) F) (witnesses (Basic.extra M) F)
    (assemble_correct hs hm)

theorem shape_schedule (φ : CNF ℕ) : Shape (schedule φ) (ClauseInput.peak φ) :=
  shape_assemble (F := ClauseInput.source φ)
    ⟨ClauseInput.sourceTable_length φ,ClauseInput.sourceTable_eq φ⟩ (count_bounds _).1

theorem Prints.gap {I : Type} [Fintype I] {P : Prefix I} {s : List Job} {K : ℕ}
    {Y : Prop} {c : ℝ} (printed : Prints (job P) s)
    (g : GridPadding.Gap P K c Y (¬Y)) (lo : 2 ≤ K) : Gap c Y s K := by
  have fit := printed.feasible printed.proper
  refine ⟨printed.proper,(printed.peak printed.proper).trans g.peak,lo,?_,?_⟩
  · intro y
    obtain ⟨_,hy⟩ := g.accept y
    exact (fit _).mpr ⟨_,hy⟩
  · intro n H hf
    exact g.reject n H ((fit _).mp hf)

theorem binary_storage_time :
    ComputableInPolyTime schedule encCNF encStorage :=
  poly_binary_jobs poly_schedule

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem composed_time (h : GapMap f L p b) :
    ComputableInPolyTime ((fun ψ => schedule (f ψ))) encCNF encStorage :=
  binary_storage_time.comp h.time

theorem schedule_gap (h : GapMap f L p b) (φ : CNF ℕ) :
    Gap (coefficient b) φ.Satisfiable (schedule (f φ)) (ClauseInput.peak (f φ)) :=
  (schedule_correct (f φ)).gap (h.gap φ) (dimensions _).low

theorem storage_gap {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b) :
    ∃ (c : ℝ) (r : CNF ℕ → List Job), 0 < c ∧
      ComputableInPolyTime r encCNF encStorage ∧ ∀ φ : CNF ℕ, ∃ K : ℕ,
        Gap c φ.Satisfiable (r φ) K ∧ Shape (r φ) K := by
  refine ⟨coefficient b,fun ψ => schedule (f ψ),coefficient_pos (Rat.cast_pos.mpr h.positive),
    composed_time h,fun φ => ?_⟩
  exact ⟨ClauseInput.peak (f φ),schedule_gap h φ,shape_schedule _⟩

end DSA.Hardness.Wire
