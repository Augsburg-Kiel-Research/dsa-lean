/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePieces

@[expose] public section

/-!
# Joining a placed prefix and a placed bisected suffix

The tall prefix jobs retain their labels and use doubled coordinates.
The suffix placement is already in half-units. Only its time stamps
are shifted, so the two copies of a short request retain their order.
-/

namespace DSA.Hardness.Wire

def doubleJob (j : Job) : Job := (j.1,j.2.1,2*j.2.2)

def joinHalves (h w : ℕ) (u : List (Item × ℕ)) (v : List (Job × ℕ)) : List (Job × ℕ) :=
  u.map (fun x => (doubleJob (extendBlue h w x.1),2*x.2)) ++
    v.map (fun x => (shift h x.1,x.2))

theorem halves_tall {c : ℕ} {l : List Job} (large : ∀ j ∈ l, c < j.2.2) :
    halves c l = l.map doubleJob := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := not_le.mpr (large j List.mem_cons_self)
    have rest := ih (fun i hi => large i (List.mem_cons_of_mem _ hi))
    unfold halves at *
    rw [List.flatMap_cons,ite_eq_right hj,ite_eq_right hj,rest]
    rfl

theorem joinHalves_fst (h w c : ℕ) {u : List (Item × ℕ)} {v : List (Job × ℕ)}
    {front : List Item} {s : List Job} (hu : u.map Prod.fst = front)
    (hv : v.map Prod.fst = halves c s) (large : ∀ x ∈ front, c < x.2.2.1) :
    (joinHalves h w u v).map Prod.fst = halves c (join h w front s) := by
  have tall : ∀ j ∈ front.map (extendBlue h w), c < j.2.2 := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact large x hx
  rw [joinHalves,List.map_append,halves_join,halves_tall tall,← hu,← hv]
  simp only [List.map_map,Function.comp_def]

variable {J I : Type} {P : Prefix J} {S : Prefix I} {c : ℕ}

theorem Prints.tall {u : List (Item × ℕ)} {y : J → ℕ}
    (h : Prints (fun j => (item P j,y j)) u) (large : ∀ j, c < P.height j) :
    ∀ x ∈ u.map Prod.fst, c < x.2.2.1 := by
  obtain ⟨l,_,_,eq⟩ := h.map Prod.fst
  rw [← eq]
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact large j

def halfOwner (P : Prefix J) (S : Prefix I) (c : ℕ) :
    (P.splice S).Halves c → J ⊕ S.Halves c
  | ⟨.inl j,_⟩ => .inl j
  | ⟨.inr i,k⟩ => .inr ⟨i,k⟩

private def halfLabels (P : Prefix J) (S : Prefix I) (c : ℕ)
    (large : ∀ j, c < P.height j) :
    J ⊕ S.Halves c ≃ (P.splice S).Halves c where
  toFun
    | .inl j => ⟨.inl j,⟨0,by unfold Prefix.halfCount; split <;> decide⟩⟩
    | .inr ⟨i,k⟩ => ⟨.inr i,k⟩
  invFun := halfOwner P S c
  left_inv := by rintro (j|⟨i,k⟩) <;> rfl
  right_inv := by
    rintro ⟨(j|i),k⟩
    · have one : (P.splice S).halfCount c (.inl j) = 1 :=
        ite_eq_right (not_le_of_gt (large j))
      have zero : k = ⟨0,by omega⟩ := Fin.ext (by omega)
      rw [zero]
      rfl
    · rfl

def halfAddress (P : Prefix J) (S : Prefix I) (c : ℕ)
    (y : J → ℕ) (z : S.Halves c → ℕ) : (P.splice S).Halves c → ℕ :=
  Sum.elim (fun j => 2*y j) z ∘ halfOwner P S c

theorem prints_joinHalves {u : List (Item × ℕ)} {v : List (Job × ℕ)}
    {y : J → ℕ} {z : S.Halves c → ℕ}
    (large : ∀ j, c < P.height j)
    (h : Prints (fun j => (item P j,y j)) u)
    (k : Prints (fun j => (job (S.halfUnits c) j,z j)) v) :
    Prints (fun i => (job ((P.splice S).halfUnits c) i,halfAddress P S c y z i))
      (joinHalves P.T S.T u v) := by
  have front := h.map (fun x => (doubleJob (extendBlue P.T S.T x.1),2*x.2))
  have right := k.map (fun x => (shift P.T x.1,x.2))
  refine (front.append right).equiv (halfLabels P S c large) ?_
  rintro (j|⟨i,t⟩)
  · change (doubleJob (extendBlue P.T S.T (item P j)),2*y j) =
      (job ((P.splice S).halfUnits c) ⟨.inl j,⟨0,by unfold Prefix.halfCount; split <;> decide⟩⟩,2*y j)
    simp [doubleJob,extendBlue,item,job,Prefix.halfUnits,Prefix.splice,Prefix.Blue,not_le_of_gt (large j)]
    split
    · exact ite_eq_left (by assumption)
    · exact ite_eq_right (by assumption)
  · rfl

theorem joinHalves_packed {y : J → ℕ} {z : S.Halves c → ℕ} {K : ℕ}
    (large : ∀ j, c < P.height j)
    (hp : (P.doubled.splice (S.halfUnits c)).Packed (Sum.elim (fun j => 2*y j) z) (2*K)) :
    ((P.splice S).halfUnits c).Packed (halfAddress P S c y z) (2*K) := by
  refine hp.refine_cells _ (halfOwner P S c) (fun _ => 0) ?_ ?_ ?_ ?_
  · rintro ⟨(j|i),k⟩ <;> rfl
  · rintro ⟨(j|i),k⟩ <;> rfl
  · rintro ⟨(j|i),k⟩
    · rw [Nat.zero_add]
      exact (ite_eq_right (not_le_of_gt (large j))).le
    · exact (Nat.zero_add _).le
  · intro i j ne eq
    exact (ne ((halfLabels P S c large).symm.injective eq)).elim

/-- Embed a bisected suffix in the even rooms. The original prefix
addresses are doubled before interpreting them in half-units. -/
theorem joinHalves_grid [Fintype J] {y : J → ℕ} {m w K : ℕ}
    (large : ∀ j, c < P.height j) (hu : P.Uniform w) (hg : P.Grid w y)
    (hp : P.Packed y K) (peak : K = (2*m-1)*w) (L : (S.halfUnits c).Layout m (2*w)) :
    ((P.splice S).halfUnits c).Packed (halfAddress P S c y L.bottom) (2*K) := by
  apply joinHalves_packed large
  have fit := P.doubled_packed hp
  have he : 2*K = (2*m-1)*(2*w) := by rw [peak]; ring
  rw [he] at fit ⊢
  exact L.embed_grid (P.doubled_uniform hu) (P.doubled_grid hg) fit

/-- Both the ordering and the addresses are certified. The suffix may
already have been printed in any valid order for the specified list. -/
theorem joinHalves_certificate [Fintype J] {y : J → ℕ} {m w K : ℕ}
    {u : List (Item × ℕ)} {v : List (Job × ℕ)} {front : List Item} {s : List Job}
    (large : ∀ j, c < P.height j) (hu : P.Uniform w) (hg : P.Grid w y)
    (hp : P.Packed y K) (peak : K = (2*m-1)*w) (L : (S.halfUnits c).Layout m (2*w))
    (h : Prints (fun j => (item P j,y j)) u)
    (k : Prints (fun j => (job (S.halfUnits c) j,L.bottom j)) v)
    (left : u.map Prod.fst = front) (right : v.map Prod.fst = halves c s) :
    (joinHalves P.T S.T u v).map Prod.fst = halves c (join P.T S.T front s) ∧
    ∃ a, ((P.splice S).halfUnits c).Packed a (2*K) ∧
      Prints (fun i => (job ((P.splice S).halfUnits c) i,a i)) (joinHalves P.T S.T u v) :=
  ⟨joinHalves_fst _ _ _ left right (left ▸ h.tall large),
    _,joinHalves_grid large hu hg hp peak L,prints_joinHalves large h k⟩

end DSA.Hardness.Wire
