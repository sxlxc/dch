module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Transfer
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Inspect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode
open SplitterFast (fastSplitter)

open Refresh CutList
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {a : Enclosed w t} {g frame startBase base last init : Heap}
  {plans : List (Packet w τ)} {prior : List (Former w τ)} {z : SiteData}
  {fresh : List GuardWindowBridge.Schedule.Event} {l r : Word} {ds output : List Signal} {done : List SiteData}

private theorem from_right {A B : Type} {xs : List A} {ys : List B} {r : A → B → Prop}
    {y : B} (al : List.Forall₂ r xs ys) (m : y ∈ ys) : ∃ x, r x y := by
  induction al with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,h⟩
    exact ih m

theorem previous_empty (al : Aligned a g τ prior plans)
    (orig : List.Forall₂ (Origin w τ) w.sites plans)
    (prev : Mixed.Sweep.Item.previous z ∈ plans.flatMap Parcel.items) : Empty g z := by
  obtain ⟨plan,mem,used⟩ := List.mem_flatMap.mp prev
  obtain ⟨_,pair⟩ := from_right al mem
  obtain ⟨y,origin⟩ := from_right orig mem
  cases plan with
  | probe => simp [Parcel.items] at used
  | reverse row lo hi =>
    cases row with
    | none => contradiction
    | some x =>
      obtain rfl := Mixed.Sweep.Item.previous.inj (List.mem_singleton.mp used)
      obtain ⟨_,owner,closed⟩ := pair.1
      have bare : z.inner = [] := by
        cases lo <;> cases hi <;> try contradiction
        exact origin.1.symm ▸ origin.2.2
      obtain ⟨_,tree⟩ := closed.tree
      have empty : z.entries = [] := by simp [SiteData.entries,bare]
      obtain ⟨_,_,_,store⟩ := (show SplitterFast.closed _ _ _ _ _ from tree).resolve_right
        (fun h => h.1 empty)
      exact ⟨owner,store,⟨closed.lo.2.1,fun l m => (closed.lo.2.2 l m).2.2.1⟩,
        ⟨closed.hi.2.1,fun l m => (closed.hi.2.2 l m).2.2.1⟩⟩

theorem split_signals (ds : List Signal) :
    (ds.flatMap Signal.ids).Perm (names ds ++ ds.flatMap (fun q => q.ids.tail)) := by
  induction ds with
  | nil => exact .nil
  | cons q ds ih =>
    have eq : q.ids = q.addr :: q.ids.tail := by
      cases q with
      | prior => rfl
      | turn o => cases o <;> rfl
    rw [List.flatMap_cons,eq]
    apply List.Perm.cons
    exact (ih.append_left _).trans (by
      simp only [List.flatMap_cons]
      exact List.perm_append_comm_assoc _ _ _)

theorem split_spare (ds : List Signal) :
    (ds.flatMap Signal.ids).Perm ((ds.filter keep).flatMap Signal.ids ++ ds.filterMap Signal.spare) := by
  induction ds with
  | nil => exact .nil
  | cons q ds ih =>
    cases q
    case' turn o => cases o
    all_goals
      simp only [List.flatMap_cons,List.filter_cons,keep,Signal.spare,Op.spare,List.filterMap_cons,
        Option.isNone_none,Option.isNone_some,ite_true,Bool.false_eq_true,ite_false,List.append_assoc]
      first | exact ih.append_left _ | exact (ih.cons _).trans List.perm_middle.symm

theorem reduce_region (reg : Region init base (ds.flatMap Signal.ids))
    (perm : output.Perm (ds.filter keep)) (away : Away init last ds)
    (keys : last.keys = init.keys \ (ds.filterMap Signal.spare).toFinset) :
    Region last base ((output.filterMap Entry.ofSignal).flatMap Entry.ids) := by
  rw [ids_of_keep (fun q m => (List.mem_filter.mp (perm.mem_iff.mp m)).2)]
  have rows := reg.perm (split_spare ds)
  obtain ⟨nd,_,dis⟩ := List.nodup_append.mp rows.unique
  refine Region.perm ⟨nd,fun _ m => rows.free _ (List.mem_append_left _ m),?_,?_⟩
    (perm.symm.flatMap_right _)
  · intro i
    rw [←Finmap.mem_keys,keys,Finset.mem_sdiff,Finmap.mem_keys,List.mem_toFinset,
      rows.domain,List.mem_append]
    have one := fun m n => dis i m i n rfl
    have two := fun n => rows.free i (List.mem_append_right _ n)
    tauto
  intro i row rd
  refine (away i ?_).trans (reg.keep i row rd)
  exact fun m => (reg.perm (split_signals ds)).free i (List.mem_append_left _ m)
    (Finmap.mem_of_lookup_eq_some rd)

theorem reduced (al : Aligned a g τ prior plans) (orig : List.Forall₂ (Origin w τ) w.sites plans)
    (arr : Arrangement w.data b startBase frame fresh l r ds done)
    (old : Decode.Retained (plans.flatMap Parcel.items) g frame ds)
    (reg : Region init base (ds.flatMap Signal.ids))
    (same : ∀ i ∈ ds.flatMap Signal.ids, init.lookup i = frame.lookup i)
    (perm : output.Perm (ds.filter keep)) (away : Away init last ds)
    (keys : last.keys = init.keys \ (ds.filterMap Signal.spare).toFinset) :
    Region last base ((output.filterMap Entry.ofSignal).flatMap Entry.ids) ∧
      ∀ e ∈ output.filterMap Entry.ofSignal, Entry.live w.data (!b) last e := by
  refine ⟨reduce_region reg perm away keys,?_⟩
  intro e m
  obtain ⟨q,mq,eq⟩ := List.mem_filterMap.mp m
  have in_ds := (List.mem_filter.mp (perm.mem_iff.mp mq)).1
  have dis := (List.nodup_append.mp (reg.perm (split_signals ds)).unique).2.2
  have off : ∀ i ∈ q.ids.tail, i ∉ names ds :=
    fun i mi n => dis i n i (List.mem_flatMap.mpr ⟨_,in_ds,mi⟩) rfl
  have moved (i) (mi : i ∈ q.ids.tail) : last.lookup i = frame.lookup i :=
    (away _ (off _ mi)).trans (same _ (List.mem_flatMap.mpr ⟨_,in_ds,List.mem_of_mem_tail mi⟩))
  have live := arr.live q in_ds
  cases q with
  | prior z =>
    obtain rfl := Option.some.inj eq
    obtain ⟨prev,stored⟩ := old z in_ds
    apply Empty.move (previous_empty al orig prev)
    exact fun _ mi => (moved _ mi).trans
      (stored _ (List.mem_of_mem_tail mi) (fun eq => off _ mi (eq.symm ▸ List.mem_map_of_mem in_ds)))
  | turn op =>
    cases op with
    | select => contradiction
    | invert j =>
      obtain rfl := Option.some.inj eq
      exact Entry.live_tail live moved
    | pause z p =>
      obtain rfl := Option.some.inj eq
      exact Body.move (body_of_clean live) moved

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
