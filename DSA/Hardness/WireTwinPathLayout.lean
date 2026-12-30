/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPathProgram

@[expose] public section

/-!
# The printed addresses give a valid paired layout

At the issuing step a request reads one entry of its coordinate table.
The seating identifies these entries with the physical locations,
including when both ranks of a pair are replaced simultaneously.
-/

namespace DSA.Hardness.Wire.Twin
open Tests Tests.Copies

variable {m q k r Q U : ℕ} {v W : Fin 3 → Fin m → Fin q}
    {f : Reports} {back : Back}

theorem seating (p : Plan v W k) (e : Fin r ≃ Fin m × Fin k)
    (cls : ∀ i, i.val < Q ↔ (rank e i).val < q)
    (h : Code.Agrees v W f) (hb : Routes p e back)
    (L : ℕ) (hm : 0 < m) (hr : 0 < r) (hu : 6 ≤ U) :
    let C := compile (program v W L) q U hm hu
    ∃ s : (C.byRank (rank e)).Seating (4*U), ∀ n, n ≤ C.last → ∀ a x,
      (points L U f back a.val (rank e x).val x.val).getD n (0,0) =
        ((s.home n a x).val,s.offset n a x) := by
  intro C
  obtain ⟨F,hF,moves,pts⟩ := (trace_program p e cls hu L h hb).frames
  let s := Frame.seatFromMoves hr hu F hF moves
  refine ⟨repeatSeat (rank e) _ hm hr hu cls s,?_⟩
  intro n hn a x
  change _ = point (Frame.whole U (routing p e 0 0) F n) a x
  rw [points,List.getD_eq_getElem?_getD]
  by_cases hn' : n < 8
  · rw [List.getElem?_append_left (by simpa using hn'),
        List.getElem?_eq_getElem (by simpa using hn'),List.getElem_map,List.getElem_range,
        Frame.whole_start hF n hn',first_eq]
    have room : home a.val x.val (back 0 x.val) (back 0 x.val) =
        (routing p e 0 0 a x).val := home_eq p e hb a x 0 0
    rw [room]
    rfl
  · rw [List.getElem?_append_right (by simp; omega),List.length_map,List.length_range]
    have later : n - 8 < ((program v W L).map (step (rank e))).length := by
      rw [List.length_map]
      rw [compile_last] at hn
      omega
    rw [pts (n-8) later a x]
    have eq : Frame.whole U (routing p e 0 0) F n = F (n-8+1) := by
      simp only [Frame.whole,ite_eq_right (by omega : ¬ n < 7)]
      rw [show n-7 = n-8+1 by omega]
    rw [eq]
    rfl

theorem layout (p : Plan v W 2) (h : Code.Agrees v W f)
    (hb : Routes p finProdFinEquiv.symm back)
    (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U) :
    let C := compile (program v W L) q U hm hu
    ∃ lay : C.tape.twins.Layout m (2*(4*U)), ∀ (i : C.Job) (j : Fin 2),
      lay.bottom (i,j) = bottom L U f back (C.step i) (C.role i).val (C.rank i).val j.val := by
  intro C
  let e : Fin (m*2) ≃ Fin m × Fin 2 := finProdFinEquiv.symm
  have cls (i : Fin (m*2)) : i.val < 2*q ↔ (rank e i).val < q := by
    obtain ⟨⟨j,k⟩,rfl⟩ := e.symm.surjective i
    rw [rank,e.apply_symm_apply]
    change k.val+2*j.val < 2*q ↔ j.val < q
    omega
  obtain ⟨s,hs⟩ := seating p e cls h hb L hm (by omega) hu
  refine ⟨C.twinLayout e s.layout,?_⟩
  intro i j
  let x := e.symm (C.rank i,j)
  have he := hs (C.step i) (Nat.le_of_lt_succ i.val.1.isLt) (C.role i) x
  have hx : rank e x = C.rank i := congrArg Prod.fst (e.apply_symm_apply (C.rank i,j))
  rw [hx] at he
  exact (congrArg (address U) he).symm

end DSA.Hardness.Wire.Twin
