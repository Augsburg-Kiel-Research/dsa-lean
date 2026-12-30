/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideRecovery

@[expose] public section

/-!
# Choosing between the simple stack and the pointwise construction
-/

namespace DSA.Join.Pivot.Outside
open Machine Finset Box Box.Algorithm
open Machine.Boxing (Item item)
open Machine.Boxing.Layers (Cells encode label labels owner container)
open Box.Fine (pointwise height chooseOrder excess)
open Sparse
open scoped Classical

def parameters (p : ℚ × List Row) : Input :=
  let xs := p.2.zipIdx
  let h := high (outside p.1 xs)
  let L := peak p.2
  let w := excess L h
  let q := min p.2.length (chooseOrder (level L h))
  (p.1,q,h,w,L+10*w,xs)

def select (p : Input) :=
  if p.2.2.2.2.2.length * p.2.2.1 ≤ p.2.2.2.1 then simple p.2.2.2.2.2 else boxes p

def run (p : ℚ × List Row) := select (parameters p)

variable {n : ℕ} {X : Instance (Fin n)} {t h : ℚ}

set_option maxHeartbeats 600000 in
theorem boxed_spec (hh : 0 < h) (hl : h ≤ X.peak)
    (hs : ∀ i, ¬X.Active i t → X.height i ≤ h) :
    let q := chooseOrder (level X.peak h)
    let w := excess X.peak h
    packed X (X.peak+10*w) (boxes (setup X t q h w (X.peak+10*w))) := by
  let q := chooseOrder (level X.peak h)
  let w := excess X.peak h
  let v := Fine.pointwise X q h (omitted X t)
  have he := omitted_perm X t
  have hn := he.nodup_iff.mpr (nodup_toList _)
  have hm (i) (hi : i ∈ omitted X t) := hs i ((mem_omitted i).mp hi)
  have hq : 2 ≤ q := Fine.order_ge_two _
  have hb := Fine.height_pos hq hh
  have hg := Fine.pointwise_bound hq hh hn hm
  have ha (i : Fin n) := Boxing.Fine.combined_spec Fin.valEmbedding i hq hh hn hm
  have hf : Fine.Bound X (height q h) (rest X t).toList v
      (1+54/(q:ℚ)^3) (Fine.error q h) := by
    refine ⟨⟨hg.good.perm.trans he,hg.good.nonempty,hg.good.inside⟩,?_⟩
    intro x
    have hu : amount X (omitted X t) x = amount X (rest X t).toList x :=
      (he.map _).sum_eq
    rw [← hu]
    exact hg.load x
  obtain ⟨hw,hb',hsq⟩ := outside_width hh hl
  have hp : (joint X t v hb).peak ≤ X.peak+w := by
    apply Instance.peak_le
    intro x
    exact (joint_load X t v hb (by simp; positivity) hf x).trans (Fine.excess_bound hh hl)
  have hu := (mul_le_mul_of_nonneg_right hp hb.le).trans hsq
  have hc : (joint X t v hb).peak + 4*w + 5*height q h ≤ X.peak+10*w := by
    change height q h ≤ w at hb'
    linarith
  obtain ⟨τ,hτ⟩ := Boxing.Layers.tag_exists Fin.valEmbedding v.groups
  obtain ⟨z,hr,hz⟩ := table_spec hb hτ hf.good hw hu hc
  exact recovery_spec hb hτ hf.good ha hr hz

theorem run_spec (X : Instance (Fin n)) (t : ℚ) :
    let h := high (outside t (items X))
    ∃ E : ℚ, 0 ≤ E ∧ packed X (X.peak+E) (run (t,rows X)) ∧
      E^11 ≤ (10^28)^11 * h^3 * (level X.peak h + 1)^12 * X.peak^8 := by
  let h := high (outside t (items X))
  obtain ⟨⟨hh,hs⟩,hl⟩ := high_bounds X t
  change 0 ≤ h at hh
  have hx : (items X).length = n := by simp [items,Machine.rows]
  have hy : (rows X).length = n := by simp [Machine.rows]
  have hr : run (t,rows X) = if (n:ℚ)*h ≤ excess X.peak h then simple (items X) else
      boxes (setup X t (min n (chooseOrder (level X.peak h))) h
        (excess X.peak h) (X.peak+10*excess X.peak h)) := by
    simp only [run,select,parameters,peak_eq,hy]
    rw [show (rows X).zipIdx = items X from rfl,hx]
    rfl
  rw [hr]
  rcases hh.eq_or_lt with he|ha
  · have hm : (n:ℚ)*h = 0 := by rw [← he,mul_zero]
    have hu : (n:ℚ)*h ≤ excess X.peak h := by
      rw [hm,excess]
      have := X.peak_nonneg
      positivity
    rw [ite_eq_left hu]
    refine ⟨0,le_rfl,simple_packed hh hs (by rw [hm]),?_⟩
    have := X.peak_nonneg
    norm_num
    positivity
  · have hw := (outside_width ha hl).1
    refine ⟨10*excess X.peak h,by positivity,?_,outside_order ha hl⟩
    split
    · exact simple_packed hh hs (by linarith)
    · rename_i hne
      rw [min_eq_right (order_cap ha hl (not_le.mp hne))]
      exact boxed_spec ha hl hs

end DSA.Join.Pivot.Outside
