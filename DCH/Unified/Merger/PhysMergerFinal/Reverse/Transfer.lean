module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Sheet
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Turn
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

variable {x : Data} {sd : Bool} {g h f : Heap} {e : Entry} {z : SiteData}

theorem Entry.mem (e : Entry) : e.addr ∈ e.ids := by
  cases e <;> exact List.mem_cons_self

theorem signal_mem (q : Signal) : q.addr ∈ q.ids := by
  cases q with
  | prior => exact List.mem_cons_self
  | turn o => cases o <;> exact List.mem_cons_self

theorem ids_of_keep {ds : List Signal} (ok : ∀ q ∈ ds, Decode.keep q = true) :
    (ds.filterMap Entry.ofSignal).flatMap Entry.ids = ds.flatMap Signal.ids := by
  induction ds with
  | nil => rfl
  | cons q ds ih =>
    have eq := ih (fun _ m => ok _ (.tail _ m))
    have := ok q List.mem_cons_self
    cases q with
    | prior => exact congrArg (List.append _) eq
    | turn o =>
      cases o with
      | select i => contradiction
      | pause | invert => exact congrArg (List.append _) eq

theorem body_of_clean (a : Clean h z) : Body h z :=
  ⟨⟨a.low,fun _ m => a.lines _ (.inl m)⟩,⟨a.high,fun _ m => a.lines _ (.inr m)⟩,a.tree,a.suspended⟩

theorem Body.mono (a : Body h z) (inc : Seed.Contains h f) : Body f z :=
  ⟨a.low.mono inc,a.high.mono inc,fun _ _ lk => inc _ _ (a.sub _ _ lk),a.suspended⟩

theorem ends_move {d : BoundRec} (a : EndRows h d)
    (eq : ∀ i ∈ boundaryIds d, g.lookup i = h.lookup i) : EndRows g d := by
  refine ⟨(eq _ List.mem_cons_self).trans a.1,fun l m => (eq _ ?_).trans (a.2 l m)⟩
  simp [boundaryIds,show d.line = some l from m]

private theorem low_move (a : EndRows h z.lo)
    (eq : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) : EndRows g z.lo := by
  apply ends_move a
  intro i m
  apply eq
  simp [boundaryIds,SiteData.ids] at m ⊢
  grind

private theorem high_move (a : EndRows h z.hi)
    (eq : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) : EndRows g z.hi := by
  apply ends_move a
  intro i m
  apply eq
  simp [boundaryIds,SiteData.ids] at m ⊢
  grind

theorem Empty.move (a : Empty h z)
    (eq : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) : Empty g z :=
  ⟨a.owner,a.storage,low_move a.low eq,high_move a.high eq⟩

theorem Body.move (a : Body h z)
    (eq : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) : Body g z := by
  refine ⟨low_move a.low eq,high_move a.high eq,?_,a.suspended⟩
  intro i r rd
  refine (eq i ?_).trans (a.sub _ _ rd)
  have := Finmap.mem_of_lookup_eq_some rd
  simp [SiteData.ids,Finmap.mem_keys,this]

theorem Entry.head (e : Entry) : e.ids = e.addr :: e.ids.tail := by cases e <;> rfl

theorem Entry.live_tail (a : Entry.live x sd h e)
    (eq : ∀ i ∈ e.ids.tail, g.lookup i = h.lookup i) : Entry.live x sd g e := by
  cases e with
  | cuts => exact Empty.move a eq
  | normal => exact Body.move a eq
  | whole =>
    exact ⟨a.1.move (fun _ m => eq _ (List.mem_append_left _ m)),
      a.2.move (fun _ m => eq _ (List.mem_append_right _ m))⟩
  | left =>
    exact ⟨a.1.move (fun _ m => eq _ (List.mem_append_left _ m)),
      ends_move a.2 (fun _ m => eq _ (List.mem_append_right _ m))⟩
  | right =>
    exact ⟨ends_move a.1 (fun _ m => eq _ (List.mem_append_left _ m)),
      a.2.move (fun _ m => eq _ (List.mem_append_right _ m))⟩

theorem Entry.live_move (a : Entry.live x sd h e) (nd : e.ids.Nodup)
    (keep : ∀ i ∈ e.ids, i ≠ e.addr → g.lookup i = h.lookup i) : Entry.live x sd g e := by
  rw [e.head] at nd keep
  exact Entry.live_tail a (fun _ m => keep _ (.tail _ m) (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m)))

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {os gs : List Op} {bs : List (StoredBand S T H)}

theorem order_fits (ord : Decode.Order τ os bs gs) :
    List.Forall₂ (Fits τ) (CellTrace.bands bs).reverse ((gs.map Signal.turn).filterMap Entry.ofSignal) := by
  have r := ord.binds
  generalize (CellTrace.bands bs).reverse = ds at *
  clear ord
  induction r with
  | nil => exact .nil
  | @cons b o _ _ a _ ih =>
    cases o with
    | select => cases b <;> contradiction
    | pause z p =>
      change Second.Plain τ b z at a
      cases b with
      | ordinary d => cases d with
        | normal => exact .cons (.normal a) ih
        | _ => contradiction
      | _ => contradiction
    | invert j =>
      cases b with
      | reversed e d =>
        cases e <;> cases d <;> try contradiction
        exact .cons (.whole (reflected_ends a).1 (reflected_ends a).2) ih
      | _ => contradiction

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
