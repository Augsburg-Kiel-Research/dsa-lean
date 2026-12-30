/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BruteReservations
public import DSA.SweepOuter
public import DSA.SweepTinySolver

@[expose] public section

namespace DSA.Brute
open Machine Machine.SweepTape

/-! Identify the exact first event list allocated by the normalized
tape algorithm. In this example the compressor receives an empty list.
Its catalog consists only of singleton blocks in the original order. -/

open Parameters Parameters.Trial

def initial (w : Tape) : InputRows :=
  let u := Padding.pad searchExponent (precisionOf w)
  (u,degree (u,w),(decoder.decode w).2)

def catalog (s : InputRows) :=
  assemble Tiny.solve (tauAt s.1 s.2.1,normalize s.1 s.2.1 (Machine.peak s.2.2) s.2.2)

def prepared (s : InputRows) : InputRows := (s.1,s.2.1,(catalog s).1)

def first (w : Tape) : Input :=
  let s := prepared (initial w)
  compile ((s.1,(build s).1),(build s).2)

def emit (f : LocalSolver) (s : InputRows) (T : Table) :=
  let q := prepared s
  (T.map (byIndex q.2.2.length)).map (fun v =>
    unpack (scale s.2.1 (Machine.peak s.2.2)) (tauAt s.1 s.2.1) (catalog s).2
      (v.map (placeEntry f (error q.2.1,(build q).1,v))))

theorem first_attempt (f : LocalSolver) (w : Tape) :
    ∃ tail, attempts f (assemble Tiny.solve) (initial w) =
      emit f (initial w) (run (first w)) ++ tail := by
  let s := initial w
  have he : guesses s = 0 :: (List.range (Sweep.lastTrial s.2.2.length s.2.1)).map Nat.succ :=
    List.range_succ_eq_map
  change ∃ _, attempts _ _ s = _
  rw [attempts,he,List.flatMap_cons,pow_zero,mul_one]
  simp only [once,packRows,List.map_map]
  exact ⟨_,rfl⟩

theorem empty_boxes {D : ℕ} (hd : 1024 ≤ D) : Tiny.solve (tau D,[]) = [] := by
  have hm : (family 0).peak ≤ 1 := by rw [peak];norm_num
  obtain ⟨γ,hγ,Y,f,g,hc,_,⟨C⟩⟩ := Tiny.solve_spec (family 0) Fin.valEmbedding []
    (tau D) (tau_pos hd) (tau_small hd) hm (fun i => Fin.elim0 i)
    (by simp) (fun i => Fin.elim0 i)
  have he : Fintype.card γ = 0 := Nat.eq_zero_of_le_zero (by simpa using hc.count)
  have hi : C.ids = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ =>
    (Fintype.card_pos_iff.mpr ⟨i⟩).ne' he
  simpa only [List.map_nil,hi] using C.contents

variable {n D : ℕ}

theorem only_individuals {Z : Instance (Fin n)} (hd : 1024 ≤ D)
    (hs : ∀ i, tau D^40 < Z.height i) :
    (assemble Tiny.solve (tau D,rows Z)).1 = rows Z := by
  have hi : ∀ x ∈ (rows Z).zipIdx, isTiny (tau D) x = false := by
    rintro ⟨r,j⟩ h
    have hr := List.mem_zipIdx h
    rw [hr.2.2]
    simp [Machine.rows,isTiny,hs]
  have he : (Machine.rows Z).zipIdx.filter (isTiny (tau D)) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx => by rw [hi x hx]; decide)
  have hr : ((Machine.rows Z).zipIdx.filter fun x => !isTiny (tau D) x) =
      (Machine.rows Z).zipIdx := List.filter_eq_self.mpr fun x hx => by simp [hi x hx]
  simp only [assemble,he,hr,empty_boxes hd,List.nil_append,collect,List.map_map]
  apply List.ext_getElem (by simp)
  intro k hk hk'
  rw [List.getElem_map,List.getElem_zipIdx]
  rfl

theorem initial_eq (ε : ℚ) (Z : Instance (Fin n)) :
    initial (input ε Z) = (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows Z) := by
  have he : (decoder.decode (input ε Z)).2 = rows Z := by
    rw [input,decoder.decode_enc]
  simp only [initial,he,degree_input]
  rw [precision_eq,parameter_input]

theorem prepared_eq {ε : ℚ} (hε : 0 < ε) :
    prepared (initial (input ε (family (countJobs (Sweep.D ε))))) =
      (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,
        rows (trial (degree_large hε)).rounded) := by
  rw [initial_eq]
  have h := allowance hε
  simp only [prepared,catalog,Machine.peak_eq,peak,normalize_eq h (trial (degree_large hε)),
    tauAt_eq h,only_individuals (degree_large hε) (no_tiny (degree_large hε))]

theorem first_eq {ε : ℚ} (hε : 0 < ε) :
    let D := Sweep.D ε
    let Z := (trial (degree_large hε)).rounded
    first (input ε (family (countJobs D))) =
      program Z (Address.layout (degree_large hε) Z) (Address.cap D)
        (Padding.pad searchExponent (Rounding.accuracy ε)) (List.finRange (countJobs D)) := by
  dsimp only
  rw [first,prepared_eq hε]
  dsimp only
  rw [build_eq (degree_large hε) (allowance hε)]
  exact compile_eq _ _ _ _ _

theorem many_states {ε : ℚ} (hε : 0 < ε) :
    let D := Sweep.D ε
    let Z := (trial (degree_large hε)).rounded
    ∃ seen j, Z.arrivals (List.finRange (countJobs D)) = List.reverse seen ++ [j] ∧
      (countJobs D).factorial ≤ (states (first (input ε (family (countJobs D)))) (item Z j)).card := by
  dsimp only
  rw [first_eq hε]
  exact many (degree_large hε) _ (allowance_table hε)

end DSA.Brute
