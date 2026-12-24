module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizePublish
import Mathlib.Tactic

/-! Reverse construction and normalized publication in a single bounded run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open Start Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {k : ℕ} {target : Refinement.RunMem} {elapsed : ℕ} {seed : CursorMem} {a : Enclosed w seed}

open Refinement (First rack arena active)
open GuardWindowBridge Schedule DisjointCoreBack
variable {events : List Event} {div : Heap} {pool : Finset Point}
variable {first : First a target elapsed τ}


def sweep (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (Indexed.program b) (both.bank (R_win+R_tp))

def finish (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (sweep b) (publish.bank (R_win+R_tp))

structure Completed (first : First a target elapsed τ) (s y : State) (events : List Event)
    (div : Heap) (pool : Finset Point) (scratch extra : Refine.Scratch) (total : ℕ) where
  original : State
  t : State
  frame : Heap
  normalizeCost : ℕ
  sta : List SiteData
  edit : List SiteData
  sweepCost : ℕ
  constructionCost : ℕ
  sw : Swept w τ (rack w events div) (bands first) (table w τ) s original constructionCost
  normal : Feeds original t frame (rack w events div) sw.zs.reverse sw.edit sta edit normalizeCost
  price : Indexed.Price sw sweepCost
  stationary : sw.zs = first.entries.filterMap Entry.stationary
  op : Opposite (K:=RevFamily w τ) (table w τ) (interiorBands (bands first))
  fresh : List (Bool × SiteData)
  heap : Heap
  weave : Woven τ (roof w τ) op sta edit fresh
  follows : Follows (Publish.order t) fresh
  published : Publish.Published y heap div (w.ext ∪ f₀) sta edit fresh
    (Emit.collect events []) (paths w div) pool [] I J K G xs
  size : y.size + events.length = t.size + (Emit.collect events []).length
  sweep : (sweep b).Runs (Refine.packed s scratch) (Refine.packed t extra) (sweepCost+1+normalizeCost)
      (limit s.size (Indexed.slack xs.length (bands first).length) f₀.keys.card)
  posting : publish.Runs t y (publicationCost sw.zs.reverse sw.edit events) t.size
  cost : total = sweepCost + 1 + normalizeCost + 1 + publicationCost sw.zs.reverse sw.edit events

/-- Reverse construction, forest refinement and physical publication,
starting directly from the decoded, stamped shelf. -/
theorem finish_runs (change : PerturbedEdit I K b p xs J G flip)
    (ok : Marked.Access w τ) (first : First a target elapsed τ) (tk : Shelf first s events div)
    (stream : LocalSearch.Stream (Emit.eventHeap events) (paths w div) pool [] events)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (scratch : Refine.Scratch) :
    ∃ y extra total, (finish b).Runs (Refine.packed s scratch) (Refine.packed y extra) total
      (limit s.size (Indexed.slack xs.length (bands first).length) f₀.keys.card) ∧
      Nonempty (Completed first s y events div pool scratch extra total) := by
  obtain ⟨v,e,k,go,i,sw,price,parked⟩ := Indexed.shelf_runs ok first tk scratch
  obtain ⟨t,g,sta,edit,n,ready⟩ := both_runs sw.feed sw.closed
  obtain ⟨y,h,post,size,op,fresh,weave,follows,pub⟩ := publish_runs change tk sw ready stream geo
  have two := both.bank_runs e ready.run
  have run := (Routine.seq_runs (Refine.main (port 27)) go two).mono le_rfl
    (max_le (Nat.le_add_right _ _) (room_bound sw go.output_size))
  have all := Routine.seq_runs (Refine.main (port 27)) run (publish.bank_runs e post)
  exact ⟨y,e,_,all.mono le_rfl (max_le le_rfl run.output_size),
    ⟨v,t,g,n,sta,edit,k,i,sw,ready,price,parked,op,fresh,h,weave,follows,pub,size,run,post,rfl⟩⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
