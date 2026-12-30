/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePieces
public import DSA.Hardness.WireEmit

@[expose] public section

/-!
# Enumerating the bisected calendar with addresses

For each firing key, print copy zero followed by copy one. This is the
order of the ordinary bisection printer whenever all requests in the
calendar lie below the given cutoff.
-/

namespace DSA.Hardness.Wire

def makeTwins (n m : ℕ) (t : ℕ → ℕ → List Pulse) (b : ℕ → ℕ → ℕ → ℕ → ℕ) :
    List (Job × ℕ) :=
  (((allKeys n m).filter fun z => Pulse.fires (t z.2.1 z.2.2) z.1).product
    (List.range 2)).map fun z => (Pulse.emit (t z.1.2.1 z.1.2.2) z.1.1,
      b z.1.1 z.1.2.1 z.1.2.2 z.2)

namespace TwinMake

variable {J : Type} {S : Prefix J} {c m w : ℕ}

def labels (small : ∀ i, S.height i ≤ c) : J × Fin 2 ≃ S.Halves c where
  toFun i := ⟨i.1,Fin.cast (show 2 = S.halfCount c i.1 from (ite_eq_left (small i.1)).symm) i.2⟩
  invFun i := (i.1,Fin.cast (show S.halfCount c i.1 = 2 from ite_eq_left (small i.1)) i.2)
  left_inv _ := rfl
  right_inv _ := rfl

def halfLayout (small : ∀ i, S.height i ≤ c) (lay : S.twins.Layout m w) :
    (S.halfUnits c).Layout m w where
  room i := lay.room ((labels small).symm i)
  offset i := lay.offset ((labels small).symm i)
  inside i := by
    have eq : (S.halfUnits c).height i = S.twins.height ((labels small).symm i) :=
      ite_eq_left (small i.1)
    rw [eq]
    exact lay.inside _
  apart i j ne meet same := by
    have eq (k : S.Halves c) :
        (S.halfUnits c).height k = S.twins.height ((labels small).symm k) :=
      ite_eq_left (small k.1)
    rw [eq,eq]
    exact lay.apart _ _ ((labels small).symm.injective.ne ne) meet same

theorem to_halves (small : ∀ i, S.height i ≤ c) (lay : S.twins.Layout m w)
    {s : List (Job × ℕ)}
    (p : Prints (fun u : J × Fin 2 => (job S u.1,lay.bottom u)) s) :
    Prints (fun j => (job (S.halfUnits c) j,(halfLayout small lay).bottom j)) s := by
  apply p.equiv (labels small)
  intro j
  refine Prod.ext ?_ rfl
  change job S j.1 = (S.start j.1,S.stop j.1,if S.height j.1 ≤ c then S.height j.1
    else 2*S.height j.1)
  rw [ite_eq_left (small _)]
  rfl

theorem halves_small {l : List Job} (small : ∀ j ∈ l, j.2.2 ≤ c) :
    halves c l = l.flatMap (fun j => (List.range 2).map fun _ => j) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have short := small j List.mem_cons_self
    have rest := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
    unfold halves at *
    rw [List.flatMap_cons,ite_eq_left short,ite_eq_left short,rest]
    rfl

end TwinMake

variable {m w c : ℕ} {C : Calendar m} {t : ℕ → ℕ → List Pulse} {b : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem makeTwins_fst (F : Faithful C t) (small : ∀ i, C.tape.height i ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (makeTwins (C.last+1) m t b).map Prod.fst = halves c (make (C.last+1) m t) := by
  have short : ∀ j ∈ make (C.last+1) m t, j.2.2 ≤ c := by
    obtain ⟨_,_,_,eq⟩ := F.make
    rw [← eq]
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact small i
  rw [TwinMake.halves_small short]
  simp only [makeTwins,make,List.map_map,List.product,List.map_flatMap,List.flatMap_map,
    Function.comp_def]

theorem makeTwins_correct (F : Faithful C t) (small : ∀ i, C.tape.height i ≤ c)
    (lay : C.tape.twins.Layout m w)
    (hb : ∀ i j, lay.bottom (i,j) = b (C.step i) (C.role i).val (C.rank i).val j.val) :
    (makeTwins (C.last+1) m t b).map Prod.fst = halves c (make (C.last+1) m t) ∧
    ∃ lay' : (C.tape.halfUnits c).Layout m w,
      Prints (fun j => (job (C.tape.halfUnits c) j,lay'.bottom j))
        (makeTwins (C.last+1) m t b) := by
  refine ⟨makeTwins_fst F small b,TwinMake.halfLayout small lay,TwinMake.to_halves small lay ?_⟩
  have E := (Prints.range (C.last+1)).product ((Prints.range 4).product (Prints.range m))
  let p := fun z : Key => Pulse.fires (t z.2.1 z.2.2) z.1
  let q := fun z : Fin (C.last+1) × Fin 4 × Fin m => C.replace z.1.val z.2.1 = true
  let k := fun z : Key × ℕ =>
    (Pulse.emit (t z.1.2.1 z.1.2.2) z.1.1,b z.1.1 z.1.2.1 z.1.2.2 z.2)
  have e : ∀ z : Fin (C.last+1) × Fin 4 × Fin m,
      p (z.1.val,z.2.1.val,z.2.2.val) = true ↔ q z := by
    intro z
    dsimp only [p,Pulse.fires,q]
    rw [F.data _ _ _ (Nat.le_of_lt_succ z.1.isLt)]
  exact (((E.select p q e).product (Prints.range 2)).map k).congr
    (fun z => Prod.ext (F.emit z.1) (hb z.1 z.2).symm)

end DSA.Hardness.Wire
