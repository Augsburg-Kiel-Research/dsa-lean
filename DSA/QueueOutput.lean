/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCharge
public import DSA.Integer
public import DSA.Queue

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The instance with consecutive labels and a computable queue key. -/

abbrev Label := ℚ × Tag
abbrev Index (q : Task) := Fin (build q).length
def record (q : Task) (u : Index q) := (build q).get u
def label (q : Task) (u : Index q) : Label := (size (job (record q u)),key (record q u))
def outputRows (q : Task) := (build q).map fun o => (job o).1
def labels (q : Task) := (build q).map fun o => (size (job o),key o)

variable {q : Task} {o : Out}

theorem record_mem (q : Task) (u : Index q) : record q u ∈ build q := List.get_mem ..

theorem record_inj (q : Task) : Function.Injective (record q) :=
  fun _ _ he => (built_nodup q).get_inj_iff.mp he

def index (ho : o ∈ build q) : Index q := ⟨_,List.idxOf_lt_length_iff.mpr ho⟩

theorem record_index (ho : o ∈ build q) : record q (index ho) = o :=
  List.idxOf_get _

def Ready.output (h : Ready q) : Instance (Index q) where
  start u := start (job (record q u))
  stop u := stop (job (record q u))
  height u := size (job (record q u))
  valid u := (h.origin (record_mem q u)).valid
  pos u := h.pos _ (h.at_size (record_mem q u)).1

theorem Ready.rows (h : Ready q) : outputRows q = Machine.rows h.output := by
  unfold outputRows
  conv => lhs; rw [← List.ofFn_get (build q),List.map_ofFn]
  rfl

theorem labels_eq (q : Task) : labels q = List.ofFn (label q) := by
  unfold labels
  conv => lhs; rw [← List.ofFn_get (build q),List.map_ofFn]
  rfl

theorem Ready.compatible (h : Ready q) : Compatible h.output (label q) := by
  intro u v he
  have hh : size (job (record q u)) = size (job (record q v)) := congrArg Prod.fst he
  have hk : key (record q u) = key (record q v) := congrArg (Prod.snd : Label → Tag) he
  obtain ⟨ha,hu⟩ := h.at_size (record_mem _ u)
  have hv := (h.at_size (record_mem _ v)).2
  rw [hh] at ha hu
  exact ⟨hh,(h.catalog ha).align _ hu _ hv hk⟩

theorem Ready.height_subset (h : Ready q) :
    univ.image h.output.height ⊆ (classes q).toFinset := by
  intro a ha
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  exact List.mem_toFinset.mpr (h.at_size (record_mem _ u)).1

variable {n d : ℕ} {X : Instance (Fin n)}

noncomputable def Ready.supplier (h : Ready (task X d)) (u : Index (task X d)) : Fin n :=
  ((mem_data X).mp (h.origin (record_mem _ u)).from_list).choose

theorem Ready.supplier_eq (h : Ready (task X d)) (u : Index (task X d)) :
    raw X (h.supplier u) = owner (record (task X d) u) :=
  ((mem_data X).mp (h.origin (record_mem _ u)).from_list).choose_spec

theorem Ready.supply_height (h : Ready (task X d)) (u : Index (task X d)) :
    h.output.height u = X.height (h.supplier u) :=
  (h.origin (record_mem _ u)).height.trans (congrArg size (h.supplier_eq u).symm)

theorem Ready.supply_live (h : Ready (task X d)) {u : Index (task X d)}
    {t : ℚ} (ht : h.output.Active u t) : X.Active (h.supplier u) t := by
  have hs := (h.origin (record_mem _ u)).supply
  rw [← h.supplier_eq] at hs
  exact ⟨hs.1.trans ht.1,ht.2.trans_le hs.2⟩

theorem Ready.supply_inj (h : Ready (task X d)) {u v : Index (task X d)}
    (ht : h.output.Meet u v) (he : h.supplier u = h.supplier v) : u = v := by
  apply record_inj (task X d)
  apply h.unique (record_mem _ _) (record_mem _ _) ht
  rw [← h.supplier_eq,← h.supplier_eq,he]

theorem Ready.peak_le (h : Ready (task X d)) : h.output.peak ≤ X.peak := by
  apply h.output.peak_le
  intro t
  let S := h.output.live t
  have hs : S.image h.supplier ⊆ X.live t := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact X.mem_live.mpr (h.supply_live (h.output.mem_live.mp hu))
  have hi : Set.InjOn h.supplier S :=
    fun _ hu _ hv => h.supply_inj (h.output.meet_of_active
      (h.output.mem_live.mp hu) (h.output.mem_live.mp hv))
  apply le_trans _ (X.load_le_peak t)
  calc
    _ = ∑ u ∈ S, X.height (h.supplier u) := sum_congr rfl fun u _ => h.supply_height u
    _ = ∑ i ∈ S.image h.supplier, X.height i := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (X.pos i).le)

theorem Ready.feasible (h : Ready (task X d)) {C : ℝ} (hc : X.Feasible C) :
    h.output.Feasible C := by
  obtain ⟨y,hy⟩ := hc
  refine ⟨fun u => y (h.supplier u),hy.nonneg,fun _ => hy.bottom _,?_,?_⟩
  · intro u
    rw [h.supply_height]
    exact hy.top _
  intro u v hn ht
  rw [h.supply_height,h.supply_height]
  obtain ⟨t,hu,hv⟩ := h.output.meet_iff.mp ht
  exact hy.sep _ _ (fun he => hn (h.supply_inj ht he))
    (X.meet_of_active (h.supply_live hu) (h.supply_live hv))

theorem Ready.integral (h : Ready (task X d)) {w : Fin n → ℕ} (hw : X.Integral w) :
    h.output.Integral (w ∘ h.supplier) :=
  fun u => (h.supply_height u).trans (hw _)

end DSA.Queue.Global
