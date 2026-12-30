/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepMenuTime

@[expose] public section

/-!
# The indexed tape menu agrees with the mathematical layout

The positive destination of a shared entry is its position plus one.
All shared entries precede the private ones. The identifiers in the
tape records therefore agree with the enumerations in the layout.
-/
namespace DSA.Machine.SweepTape
open DSA.Parameters DSA.Reserve.Scales DSA.Address

variable {n D pad : ℕ}

theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_range,List.getElem_map,List.getElem_finRange]
  rfl

def face (h : ℚ) : Choice D → Face
  | .inl none => extra D h
  | .inl (some c) => ordinary D c.1.val c.2.val h
  | .inr u => reservation D u.1.val u.2.val h

def EnoughSpace (D pad : ℕ) : Prop := ∀ j ≤ D+1, count (base D) j ≤ pad

theorem grids_eq (hp : EnoughSpace D pad) (h : ℚ) :
    grids pad D h = (Menu.cells D).map (fun c => face h (.inl c)) := by
  rw [grids,Menu.cells,List.map_cons,List.map_flatMap,range_eq,List.flatMap_map]
  congr 1
  apply congrArg (fun f => (List.finRange (D+2)).flatMap f)
  funext j
  rw [slots,min_eq_right (hp _ (Nat.le_of_lt_succ j.isLt)),range_eq,List.map_map,List.map_map]
  rfl

theorem privates_eq (hp : EnoughSpace D pad) (h : ℚ) :
    privates pad D h = (Menu.cuts D).map (fun u => face h (.inr u)) := by
  rw [privates,Menu.cuts,List.map_flatMap]
  simp only [cutList,min_eq_right (hp _ le_rfl),range_eq,List.flatMap_map,List.map_map]
  rfl

theorem faces_eq (hp : EnoughSpace D pad) (h : ℚ) :
    grids pad D h ++ privates pad D h = (Menu.all D).map (face h) := by
  rw [grids_eq hp,privates_eq hp,Menu.all,List.map_append,List.map_map,List.map_map]
  rfl

theorem shared_index (c : Shared D) :
    (Address.option D (.inl c)).val = (Address.number D c).val := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Menu.mem_cells c)
  subst c
  have hm : i.val < ((Menu.cells D).map (Sum.inl (β := Fixed D))).length := by simp
  have ha : i.val < (Menu.all D).length := by
    rw [Menu.all,List.length_append]
    exact hm.trans_le (Nat.le_add_right _ _)
  have he : (Menu.all D)[i.val] = .inl ((Menu.cells D)[i.val]) := by
    exact (List.getElem_append_left hm).trans (List.getElem_map _)
  change (Menu.option D (.inl ((Menu.cells D)[i.val]))).val =
    (Menu.number D ((Menu.cells D)[i.val])).val
  rw [← he,Menu.option,Menu.number,Menu.get_index,Menu.get_index]

theorem face_ok (h : ℚ) (x : Choice D) :
    (face h x).1 = true ↔ Address.legal h x := by
  rcases x with (_|c)|u
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · simp only [face,reservation,Bool.and_eq_true,decide_eq_true_eq,Address.legal,Address.cut]

theorem face_left (h : ℚ) (x : Choice D) :
    (face h x).2.2.1 = (Address.span x).lo := by rcases x with (_|c)|u <;> rfl

theorem face_right (h : ℚ) (x : Choice D) :
    (face h x).2.2.2.1 = (Address.span x).hi := by rcases x with (_|c)|u <;> rfl

theorem face_dest (h : ℚ) (x : Choice D) :
    (if (face h x).2.1 then Address.code x + 1 else 0) = dest (Address.place x).dest := by
  rcases x with c|u
  · have hs : (face h (.inl c)).2.1 = true := by cases c <;> rfl
    rw [hs,ite_eq_left rfl,Address.code,shared_index]
    rfl
  · rfl

theorem indexed (hd : 1024 ≤ D) (Z : Instance (Fin n)) (i : Fin n) (x : Choice D) :
    placeOf (face (Z.height i) x,Address.code x) =
    (entry Z (layout hd Z) (cap D) i (Address.code x)).2 := by
  have he : (face (Z.height i) x).1 = decide (Address.code x ≤ cap D ∧
      (layout hd Z).Legal Z i (Address.code x)) := by
    apply Bool.eq_iff_iff.mpr
    rw [face_ok,decide_eq_true_iff,and_iff_right (code_le _),layout_legal,decode_code]
  simp only [placeOf,entry,he,face_left,face_right,face_dest,layout_span,decode_code]
  simp only [layout,decode_code]

theorem options_eq (hd : 1024 ≤ D) (hp : EnoughSpace D pad)
    (Z : Instance (Fin n)) (i : Fin n) :
    options pad D (Z.height i) = (candidates Z (layout hd Z) (cap D) i).map Prod.snd := by
  have hl : (Menu.all D).length = cap D + 1 := by
    have hc : 0 < Fintype.card (Choice D) := Fintype.card_pos_iff.mpr ⟨.inl none⟩
    rw [Address.cap,Nat.sub_add_cancel hc]
    exact Menu.size _ (Menu.all_nodup D) Menu.mem_all
  rw [options,faces_eq hp,candidates]
  apply List.ext_getElem (by simp [hl])
  intro k hk hk'
  simp only [List.length_map,List.length_zipIdx] at hk
  rw [List.getElem_map,List.getElem_zipIdx,List.getElem_map,Nat.zero_add,
    List.getElem_map,List.getElem_map,List.getElem_range]
  have he : Address.code (Menu.all D)[k] = k :=
    congrArg Fin.val (Menu.get_index _ (Menu.all_nodup D) Menu.mem_all k hk)
  exact (congrArg (fun c => placeOf (face (Z.height i) (Menu.all D)[k],c)) he.symm).trans
    ((indexed hd Z i _).trans (congrArg (fun c => (entry Z (layout hd Z) (cap D) i c).2) he))

theorem face_budget (c : Shared D) :
    (face 0 (Sum.inl c : Choice D)).2.2.2.2 = Address.budget c := by cases c <;> rfl

theorem bounds_eq (hd : 1024 ≤ D) (hp : EnoughSpace D pad) (Z : Instance (Fin n)) :
    ((grids pad D 0).zipIdx).map boundOf = bounds (layout hd Z) := by
  have hl := Menu.size _ (Menu.cells_nodup D) Menu.mem_cells
  rw [grids_eq hp,bounds]
  apply List.ext_getElem (by simp [hl])
  intro k hk hk'
  simp only [List.length_map,List.length_zipIdx] at hk
  rw [List.getElem_map,List.getElem_zipIdx,List.getElem_map,Nat.zero_add,
    List.getElem_map,List.getElem_finRange]
  have he : (Address.number D).symm ⟨k,by rw [← hl]; exact hk⟩ = (Menu.cells D)[k] :=
    (Equiv.symm_apply_eq _).mpr (Menu.get_index _ (Menu.cells_nodup D) Menu.mem_cells k hk).symm
  change (k+1,(face 0 (Sum.inl (Menu.cells D)[k] : Choice D)).2.2.2.2) =
    (k+1,Address.budget ((Address.number D).symm ⟨k,_⟩))
  rw [he,face_budget]

theorem build_eq (hd : 1024 ≤ D) (hp : EnoughSpace D pad) (Z : Instance (Fin n)) :
    build (pad,D,rows Z) =
      (bounds (layout hd Z),(List.finRange n).map (bundle Z (layout hd Z) (cap D))) := by
  change (((grids pad D 0).zipIdx).map boundOf,(rows Z).zipIdx.map (offer pad D)) = _
  rw [bounds_eq hd hp Z]
  congr 1
  unfold rows
  apply List.ext_getElem (by simp)
  intro k hk hk'
  rw [List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add,
    List.getElem_map,List.getElem_finRange]
  simp only [offer,bundle,options_eq hd hp]
  rfl

end DSA.Machine.SweepTape
