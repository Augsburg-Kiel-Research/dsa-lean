/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BisectFormulaParts

@[expose] public section

/-!
## Identifying the bisected requests

For a separating prefix followed by short tests, the half-unit
calendar can be packed using the repeated suffix. At each filled
slot the two halves of filler number j correspond to the available
half-unit cells numbered 2j and 2j+1.
-/

namespace DSA.Hardness.Prefix

variable {J I : Type} (P : Prefix J) (S : Prefix I) (c K : ℕ)

private theorem pull_half {X : Prefix J} {Y : Prefix I} {y : I → ℕ} {H : ℕ}
    (f : J → I) (inj : Function.Injective f)
    (start : ∀ i, Y.start (f i) = X.start i)
    (stop : ∀ i, Y.stop (f i) = X.stop i)
    (height : ∀ i, Y.height (f i) = X.height i)
    (hp : Y.Packed y H) : X.Packed (y ∘ f) H := by
  refine ⟨hp.nonneg,fun i => hp.bottom (f i),?_,?_⟩
  · intro i
    simpa only [input, height, Function.comp_apply] using hp.top (f i)
  · intro i j ne meet
    have mt : Y.input.Meet (f i) (f j) := by
      simpa only [Instance.Meet, input, start, stop] using meet
    simpa only [input, height, Function.comp_apply] using hp.sep _ _ (inj.ne ne) mt

theorem halfCount_le (i : J) : P.halfCount c i ≤ 2 := by
  unfold halfCount
  split <;> decide

def asTwin : (P.splice S).Halves c → J ⊕ I × Fin 2
  | ⟨.inl j,_⟩ => .inl j
  | ⟨.inr i,k⟩ => .inr (i,Fin.castLE ((P.splice S).halfCount_le c _) k)

theorem asTwin_injective (large : ∀ j, c < P.height j) :
    Function.Injective (P.asTwin S c) := by
  rintro ⟨(j | i),k⟩ ⟨(j' | i'),k'⟩ eq
  · have same : j = j' := Sum.inl.inj eq
    subst j'
    have one : (P.splice S).halfCount c (.inl j) = 1 :=
      ite_eq_right (not_le_of_gt (large j))
    have h : k = k' := by omega
    rw [h]
  · contradiction
  · contradiction
  · have same : i = i' := congrArg Prod.fst (Sum.inr.inj eq)
    subst i'
    have hv : k.val = k'.val := congrArg (fun z : I × Fin 2 => z.2.val) (Sum.inr.inj eq)
    rw [Fin.ext hv]

theorem halfUnits_of_twins (large : ∀ j, c < P.height j) (small : ∀ i, S.height i ≤ c)
    {y : J ⊕ I × Fin 2 → ℕ} (hp : (P.doubled.splice S.twins).Packed y (2*K)) :
    ((P.splice S).halfUnits c).Packed (y ∘ P.asTwin S c) (2*K) := by
  refine pull_half _ (P.asTwin_injective S c large) ?_ ?_ ?_ hp
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩
    · exact (ite_eq_right (not_le_of_gt (large j))).symm
    · exact (ite_eq_left (small i)).symm

variable [Fintype J]

def asFiller : (P.fill K).Halves c → P.Halves c ⊕ (P.halfUnits c).Extra (2*K)
  | ⟨.inl j,k⟩ => .inl ⟨j,k⟩
  | ⟨.inr e,k⟩ => .inr ⟨e.1, ⟨2*e.2.val+k.val, by
      rw [P.halfUnits_extra]
      have := k.isLt.trans_le ((P.fill K).halfCount_le c _)
      have := e.2.isLt
      omega⟩⟩

theorem asFiller_injective : Function.Injective (P.asFiller c K) := by
  rintro ⟨(j | ⟨t,i⟩),k⟩ ⟨(j' | ⟨t',i'⟩),k'⟩ eq
  · have same : j = j' := congrArg Sigma.fst (Sum.inl.inj eq)
    subst j'
    have hv : k.val = k'.val :=
      congrArg (fun z : P.Halves c => z.2.val) (Sum.inl.inj eq)
    rw [Fin.ext hv]
  · contradiction
  · contradiction
  · have same : t = t' := congrArg Sigma.fst (Sum.inr.inj eq)
    subst t'
    have hv : 2*i.val+k.val = 2*i'.val+k'.val :=
      congrArg (fun z : (P.halfUnits c).Extra (2*K) => z.2.val) (Sum.inr.inj eq)
    have := k.isLt.trans_le ((P.fill K).halfCount_le c _)
    have := k'.isLt.trans_le ((P.fill K).halfCount_le c _)
    have he : i = i' := Fin.ext (by omega)
    subst i'
    rw [show k = k' from Fin.ext (by omega)]

theorem halfUnits_fill (hc : 1 ≤ c) {y : P.Halves c → ℕ}
    (hp : (P.halfUnits c).Packed y (2*K)) :
    ∃ z, ((P.fill K).halfUnits c).Packed z (2*K) := by
  obtain ⟨z,hz⟩ := (P.halfUnits c).fill_packed _ hp
  refine ⟨_,pull_half _ (P.asFiller_injective c K) ?_ ?_ ?_ hz⟩
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩
    · rfl
    · exact (ite_eq_left hc).symm

end DSA.Hardness.Prefix
