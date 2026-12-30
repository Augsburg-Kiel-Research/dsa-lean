/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailAudit

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e g : Fin p.Q → ℕ} {ts : List Job} {a : Job}


abbrev pad (p : Params) := Batch.budget (bound (Code.numbers p))

def ExactStep (v : Event) :=
  let R := Code.queues hr
  ∃ e g i, e ≤ initial R ∧ Next (upper R) (tag R) e g i ∧
    v.1 = job (upper R) (tag R) i (e (tag R i)) ∧ v.2.1 = options hr e ∧
    v.2.2.1 = options hr g ∧ (v.2.2.2.1:ℝ) = opt (state R e) ∧
    (v.2.2.2.2:ℝ) = opt (state R g)

theorem one_event {i : Code.Group hr}
    (hy : Y.peak = 1) (he : e ≤ initial (Code.queues hr))
    (hs : Next (upper (Code.queues hr)) (tag (Code.queues hr)) e g i)
    (ht : Trail (upper (Code.queues hr)) (tag (Code.queues hr)) e (a::ts))
    (ha : a = job (upper (Code.queues hr)) (tag (Code.queues hr)) i
      (e (tag (Code.queues hr) i))) :
    let v := event (Code.source Y p r) (pad p) (a::ts)
    ExactStep hr v ∧ (gain v:ℝ) = opt (state (Code.queues hr) g) - opt (state (Code.queues hr) e) := by
  obtain ⟨_,_,_,hl⟩ := exact_result hr he (spells hr e) hy
  obtain ⟨_,_,_,hh⟩ := exact_result hr (hs.1.le.trans he) (spells hr g) hy
  simp only [event,List.drop_succ_cons,List.drop_zero,caps_eq hr ht,
    caps_eq hr (ht.rest hs ha)]
  exact ⟨⟨e,g,i,he,hs,ha,rfl,rfl,hl,hh⟩,(Rat.cast_sub ..).trans (congrArg₂ (· - ·) hh hl)⟩

theorem inspect (hy : Y.peak = 1) (δ : ℚ) (he : e ≤ initial (Code.queues hr))
    (ht : Trail (upper (Code.queues hr)) (tag (Code.queues hr)) e ts) :
    let R := Code.queues hr
    let vs := flagged (Code.source Y p r) (pad p) δ ts
    (vs = [] → opt (upper R) ≤ opt (state R e) + (ts.length:ℝ)*δ) ∧
    ∀ v ∈ vs, ExactStep hr v ∧ δ < gain v := by
  induction ts generalizing e with
  | nil =>
    rw [ht.done]
    refine ⟨fun _ => ?_,by simp [flagged]⟩
    simp [state,zero_opt]
  | cons a ts ih =>
    obtain ⟨i,g,hs,ha⟩ := ht.first
    obtain ⟨hx,hh⟩ := one_event hr hy he hs ht ha
    obtain ⟨hu,hv⟩ := ih (hs.1.le.trans he) (ht.rest hs ha)
    simp only [flagged_cons,List.length_cons,Nat.cast_succ]
    split
    next hg =>
      refine ⟨by simp,?_⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨hx,hg⟩
      · exact hv _ h
    next hg =>
      refine ⟨fun h => ?_,hv⟩
      have hh' := Rat.cast_le (K := ℝ) |>.mpr (le_of_not_gt hg)
      rw [hh] at hh'
      linarith [hu h]

theorem threshold_eq (hc : Queue.Compatible Y r) (hy : Y.peak = 1) :
    (thresholdGain (Code.source Y p r) (pad p) : ℝ) =
      (p.a:ℝ)*opt (lower (Code.queues hr))/(p.Q*depth p) := by
  obtain ⟨_,_,_,hh⟩ := exact_result hr le_rfl (empty hr hc) hy
  change (((p.a * (solve (Code.source Y p r,[]) (pad p)).1 / ((p.Q:ℚ)*depth p)):ℚ):ℝ) = _
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,hh]
  rfl

end DSA.Join.BatchPair.SplitCode
