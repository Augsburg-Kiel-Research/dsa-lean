/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachinePack
public import DSA.Finish

@[expose] public section

/-!
# A standalone polynomial-time machine for small requests

On the standard binary input, compute the peak, run the small packing
at that cap and restore integral addresses when applicable. The machine
is polynomial in the whole input, including the binary accuracy.
The approximation guarantee assumes the small-height hypothesis.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def atCap (p : LocalData) :=
  (Layers.solve (p.1,p.2.zipIdx)).map Prod.snd

def small (p : Data) :=
  finish (p.2,atCap ((p.1,peak p.2),p.2))

def smallTape (w : Tape) := outputCode (small (decoder.decode w))

theorem atCap_time : ComputableInPolyTime atCap localCode outputCode := by
  have hp := fst (encProd encRat encRat) (encList rowCode)
  have he := Layers.solve_time.comp (hp.prod ((zipIdx rowCode).comp (snd _ _)))
  exact (ComputableInPolyTime.map (snd encUnary encRat)).comp he

theorem small_time : ComputableInPolyTime small dataCode outputCode := by
  have hr := snd encRat (encList rowCode)
  exact finish_time.comp (hr.prod (atCap_time.comp (((fst _ _).prod (peak_time.comp hr)).prod hr)))

theorem smallTape_time : ComputableInPolyTime smallTape encBits encBits :=
  (small_time.comp decoder.computableInPolyTime).of_enc_eq fun _ => rfl

variable {n : ℕ} (X : Instance (Fin n)) {a C : ℚ}

theorem atCap_eq (ha : 0 < a) (h1 : a ≤ 1) (hx : ∀ i, X.height i ≤ Box.rho a*C) :
    atCap ((a,C),rows X) = List.ofFn (Box.Algorithm.smallPack X a Finset.univ C) := by
  have ht : (rows X).zipIdx = (List.finRange n).map (item X Fin.valEmbedding) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows,item]
  have hs : (Finset.univ : Finset (Fin n)).sort = List.finRange n :=
    List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) (List.sortedLT_finRange n)
      (by simp)
  simp only [atCap,ht,Layers.solve_eq X Fin.valEmbedding ha h1 (List.nodup_finRange n)
    (fun i _ => hx i),List.map_map,Box.Algorithm.smallPack,hs]
  rw [List.finRange,List.map_ofFn]
  rfl

theorem smallTape_correct (ha : 0 < a) (h1 : a ≤ 1)
    (hx : ∀ i, X.height i ≤ Box.rho a*X.peak) :
    ∃ y : Fin n → ℚ, smallTape (input a X) = output y ∧
      X.Approx (1+a) (fun i => (y i : ℝ)) (↑((1+a)*X.peak : ℚ)) ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b) := by
  have hy : X.Approx (1+a)
      (fun i => (Box.Algorithm.smallPack X a Finset.univ X.peak i : ℝ))
      (↑((1+a)*X.peak : ℚ)) := by
    refine ⟨Box.Algorithm.smallPack_fits X ha h1 le_rfl hx,?_⟩
    rintro T ⟨z,hz⟩
    push_cast
    exact mul_le_mul_of_nonneg_left hz.peak_le (by positivity)
  obtain ⟨z,he,hz,hi⟩ := finish_correct X hy
  refine ⟨z,?_,hz,hi⟩
  rw [smallTape,input,decoder.decode_enc,small]
  dsimp only
  rw [peak_eq,atCap_eq X ha h1 hx,he]
  rfl

end DSA.Machine.Boxing
