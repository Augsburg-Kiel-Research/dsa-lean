/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectBudget

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The recursive projection. Induction is on remaining address
depth, not on the number of requests. A call at depth zero can still
make a shared room for tiny portions. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {D : Layout X p} {z : ι → ℚ} {F A B T K : Finset Seg} {R I J : Seg}

variable {S : Finset Seg} {k : ℕ}

omit [DecidableEq ι] in
theorem Plan.charge {a b : ι → ℚ} {n : ℕ} {u v : ℚ} {E : Finset (Entry ι)}
    (h : Plan X p z R a n u E)
    (hb : ∀ i, 0 ≤ b i) (hl : ∀ t, mass X b t ≤ v) :
    Plan X p z R (fun i => a i + b i) n (u+v) E := by
  apply h.weaken (Contains.refl _) le_rfl (fun i => le_add_of_nonneg_right (hb i))
  intro t
  rw [mass_add]
  linarith [hl t]

theorem span_mono {x u v : ℚ} (h : u ≤ v) : Contains (span x v) (span x u) :=
  ⟨le_rfl,add_le_add_right h _⟩

namespace Family
variable (L : Family D)

def Target (L : Family D) (z : ι → ℚ) (k : ℕ) :=
  ∀ (R : Seg) (F : Finset Seg), Proper R → Valid F R.1 R.2 p.q →
    (∀ x, depth F x ≤ k) → ∀ a : ℚ, ∃ E, Plan X p z
      (span a (p.stretch (k+1)*width R)) (L.ask F R) (p.budget k) (p.loss k R) E

def leftOver (F A B : Finset Seg) := F \ (A ∪ B)

theorem covered (ht : Tiling R (endpoints A) T)
    (hv : Valid F R.1 R.2 p.q) (hp : Protected F S A B R.1 R.2 p.q p.r p.b)
    (hd : ∀ x, depth F x ≤ k)
    (ih : ∀ j < k, L.Target z j) (a : ℚ) :
    ∃ E, Plan X p z (span a (p.stretch k * total (retained T A)))
      (fun i => L.pay A i + L.parts (leftOver F A B) (retained T A) i)
      (∑ I ∈ retained T A, p.budget (k-depth A I.1))
      (∑ I ∈ retained T A, p.loss (k-depth A I.1) I) E := by
  let K := retained T A
  let G := leftOver F A B
  let f := spread a (p.stretch k) K
  have hk : K ⊆ T := retained_sub _ _
  have hs := p.stretch_one k
  have hf : Monotone f := spread_mono _ _ hs
  have hi := spread_inside ht hk a hs
  have hm (i) (h : i ∈ L.jobs A) := L.middle i (mem_filter.mp h).1
  have hw (i) (h : i ∈ L.jobs A) : X.height i ≤ width (mapped f (D.addr i)) := by
    have hI := (mem_filter.mp h).2
    have he := ht.compact_fixed (Subset.refl _) hI (D.proper i)
      (hv.contains (hp.fixed hI))
    apply (D.size i).trans
    unfold f
    rw [spread_width a _ he]
    exact le_mul_of_one_le_left (D.proper i).width.le hs
  have hfix := singles_plan (z := z) D hf (fun i h => (hm i h).1) hw
    (fun i h hl => (hl.not_ge (hm _ h).2).elim) (fun i _ => hi (D.addr i))
  refine (L.join_tiles (F := G) (n := fun I => p.budget (k-depth A I.1))
    (u := fun I => p.loss (k-depth A I.1) I) ht hk hf (fun I _ => hi I) hfix ?_ ?_ ?_).imp
      (fun _ h => h.1)
  · intro i h
    refine ⟨(hm i h).1,fun hg => ?_⟩
    exact (mem_sdiff.mp (mem_filter.mp hg).2).2 (mem_union_left _ (mem_filter.mp h).2)
  · intro i h I hI ho
    have hh := (mem_filter.mp h).2
    exact ht.fixed (hk hI) (left_endpoint hh) (right_endpoint hh) ho
  intro I hI
  have hi' : 0 < depth A I.1 := (mem_filter.mp hI).2
  have hl := (depth_le hp.fixed).trans (hd I.1)
  have hj : k-depth A I.1 < k := by omega
  have hg : G ⊆ F \ A := by
    intro J hJ
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hJ
    exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_union_left _ h)⟩
  have ha := ht.depth_drop (Subset.refl _) (hk hI) hp.fixed hd
    ((within_sub G I).trans hg) (within_fits G I)
  have hv' := within_valid (hv.subset (hg.trans sdiff_subset)) I
  obtain ⟨E,hE⟩ := ih _ hj I (within G I) (ht.valid _ (hk hI)) hv' ha (f I.1)
  unfold f
  rw [spread_tile ht hk a _ hI]
  exact ⟨E,hE.mono (span_mono (mul_le_mul_of_nonneg_right (p.stretch_mono hj)
    (ht.valid _ (hk hI)).width.le)) le_rfl le_rfl⟩

theorem call_step (ht : Tiling R (endpoints A) T)
    (hv : Valid F R.1 R.2 p.q) (hp : Protected F S A B R.1 R.2 p.q p.r p.b)
    (hd : ∀ x, depth F x ≤ k)
    (hs : S.card*p.η ≤ (p.q:ℚ))
    (hf : ∀ I ∈ leftOver F A B, width I ≤ p.η*width R)
    (hw : p.tip ≤ width R) (ih : ∀ j < k, L.Target z j) (a : ℚ) :
    ∃ E, Plan X p z (span a (p.stretch (k+1)*width R))
      (L.ask F R) (p.budget k) (p.loss k R) E := by
  let K := retained T A
  let G := leftOver F A B
  have hk : K ⊆ T := retained_sub _ _
  obtain ⟨E,hE⟩ := L.covered ht hv hp hd ih a
  obtain ⟨W,hW⟩ := L.room_plan ht (show T \ K ⊆ T from sdiff_subset) hf hw
    (a+p.stretch k*total K) z
  have hK := total_nonneg ht hk
  have hu := total_nonneg ht (show T \ K ⊆ T from sdiff_subset)
  have h0 := p.bp
  have h1 := p.stretch_one k
  have hr := p.tip_pos.trans_le hw
  have hh := hE.append hW (mul_nonneg (by linarith) hK)
    (mul_nonneg (by linarith) (add_nonneg hu (mul_nonneg h0.le hr.le)))
  have hb (t) : mass X (L.pay B) t ≤ p.b*width R :=
    (L.pay_mass B (fun _ hi => hv.proper (hp.loss hi)) t).trans hp.cost
  have h := hh.charge (L.pay_nonneg B) hb
  have hsum (i) : L.ask F R i =
      L.pay A i + L.parts G K i + L.parts G (T \ K) i + L.pay B i := by
    have hh := L.split_tiles (F := G) ht
      (fun _ hi => hv.contains (mem_sdiff.mp hi).1)
      (fun _ hi _ hx => hp.clean hi hx) i
    rw [L.split_loss hp.fixed hp.loss hp.disjoint]
    change L.pay A i + L.ask G R i + _ = _
    rw [hh,add_assoc (L.pay A i) (L.parts G K i)]
    unfold parts
    rw [add_comm (∑ I ∈ K, _),sum_sdiff hk]
  change Plan X p z _ (fun i => L.pay A i + L.parts G K i +
    L.parts G (T \ K) i + L.pay B i) _ _ _ at h
  rw [← funext hsum,add_zero] at h
  have hn := ht.total_count hv hp hs hd
  refine ⟨_,h.mono (span_mono (p.stretch_step ht hk k)) hn ?_⟩
  refine p.charge ht hk k (fun I => k-depth A I.1) ?_ (le_trans (Nat.le_succ _) hn)
  intro I hi
  have hh : 0 < depth A I.1 := (mem_filter.mp hi).2
  have hl := (depth_le hp.fixed).trans (hd I.1)
  omega

theorem call (L : Family D) (z : ι → ℚ) (k : ℕ) : L.Target z k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R F hr hv hd a
    by_cases hw : p.tip ≤ width R
    · let S := F.filter fun I => p.η*width R ≤ width I
      have hs : S ⊆ F := filter_subset _ _
      have hn := hv.starts hr hs (fun I hi => (mem_filter.mp hi).2)
      obtain ⟨A,B,hp⟩ := hv.protect (le_of_lt hr) hs p.hq p.bp p.rb
      obtain ⟨T,ht⟩ := tiles hr (endpoints A)
      refine L.call_step ht hv hp hd hn ?_ hw ih a
      intro I hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun h => hj (mem_union_left _
        (hp.starts (mem_filter.mpr ⟨hi,h.le⟩)))
    obtain ⟨E,hE⟩ := L.stop z hr (fun _ h => hv.contains h) a
    exact ⟨E,hE.mono (span_mono (le_mul_of_one_le_left hr.width.le (p.stretch_one _)))
      (Nat.zero_le _) ((le_of_not_ge hw).trans (p.loss_tip _ hr))⟩

end Family

end
end DSA.Project
