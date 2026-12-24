module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath WindowQueue
open DCH.JoinDelete.Physical (Directory)

def FacingClear (x : Data) (d : Bool) (p : Loc) (t : Store R_win 10) :=
  ∀ z ∈ exterior t (x.archive (!d)), ∀ b ∈ [z.lo,z.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ v ∈ l.hitA, ∀ w ∈ l.hitB, v ≠ p ∧ w ≠ p

/-- State after the 32-port queue pass. Old splitter handles and boundary
records are still present. Rays have not yet been published. -/
structure QueuedOutput (r : ℕ) (I J : Inputs) (G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (zs : List SiteData) (t : Store R_win 10) : Prop where
  lanes : TaggedLanes t.heap J G
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  hull : (mainBank t).reg 20 = a.preHull ∧ (mainBank t).reg 21 = a.postHull
  selection : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  facing : FacingClear x b a.pivot t
  head : t.reg (win 1) = front (zs.map SiteData.addr)
  order : zs.Perm (queueSites x t)
  small : zs.length ≤ 32
  reserve : archiveReserve (exterior t (x.archive false)) +
    archiveReserve (exterior t (x.archive true)) + archiveReserve zs = x.reserve
  frame : ∃ core saved, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
    Rows core zs ∧ Chains core (exteriorIds t x) ∧ QueueFrame x r b flip a lo hi t core saved

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}

theorem Queued.output (q : Queued x r b flip a lo hi v t f zs)
    (out : IndexedSpliceOutput D r I K u u' cost b p xs J G flip pkt h f x a lo hi v) :
    QueuedOutput r I J G u u' b flip p xs f x a lo hi zs t := by
  have sel (i) := (keep_selected q.keep i).trans (out.splice.selection i)
  refine ⟨q.lanes (spliced_tagged_lane out.splice),q.names out.names,
    ⟨(q.keep 20 (by decide)).trans out.splice.hull.1,(q.keep 21 (by decide)).trans out.splice.hull.2⟩,
    sel,?_,q.head,?_,q.small,?_,q.finalFrame⟩
  · intro z mz e me kind l ml i mi j mj
    obtain ⟨_,_,_,_,_,_,st,_⟩ := out.splice.state
    obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
    obtain ⟨_,_,_,_,_,_,_,live,_,_,_,_,_,_,_,pad,cert,_⟩ := st.history
    obtain ⟨m,off⟩ := List.mem_filter.mp mz
    have miss : ¬ selected t z.addr := of_decide_eq_true off
    exact not_or.mp (fun touch => miss ((port_selection _).mp
      (affected_oriented (orientedHits ready.logic) live.graph pad cert out.chords ready.near sel m me kind ml mi mj touch)))
  · simpa only [queueSites,extracted,keep_selected q.keep] using q.order
  simpa only [exterior,keep_selected q.keep] using q.reserve

theorem boundedQueuedSplice_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi zs, (queuedSpliceRoutine flip).Runs s t
      (C_queue * (1+xs.length)) (C_core * volume I + C_queue_space * (1+xs.length) + f.keys.card) ∧
      QueuedOutput r I J G u u' b flip p xs f x a lo hi zs t := by
  obtain ⟨t,_,u',x,a,lo,hi,zs,run,_,out,q⟩ := queuedSplice_runs rep fixed edit part cur root input
  exact ⟨t,u',x,a,lo,hi,zs,run,q.output out⟩

end DCH.Unified.Merger.DisjointCoreWindow
