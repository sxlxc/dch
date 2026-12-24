module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Program
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed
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

def finish (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (program b) (publish.bank (R_win+R_tp))

theorem shelf_runs (ok : Marked.Access w τ) (first : First a target elapsed τ)
    (tk : Shelf first s events div) (scratch : Refine.Scratch) :
    ∃ t e k, (program b).Runs (Refine.packed s scratch) (Refine.packed t e) k
      (s.size + slack xs.length (bands first).length) ∧
      ∃ i, ∃ sw : Swept w τ (rack w events div) (bands first) (table w τ) s t i, Price sw k ∧ sw.zs = first.entries.filterMap Entry.stationary := by
  have inc : Seed.Contains w.ext (rack w events div) :=
    fun _ _ lk => (swapSplit tk.storage).read ((swapSplit tk.split).read (TieBookWrapper.leftRead lk))
  have head : saved s (arg 3) = cur first.entries := by
    rw [tk.bank _ (by decide),first.ordered.saved_eq,Function.update_self]
  have empty : saved s (arg 9) = .nil := by
    rw [tk.bank _ (by decide),first.ordered.saved_eq,Function.update_of_ne (by decide : arg 9 ≠ arg 3)]
    exact first.pass.empty
  exact assemble_runs ok (history first).repaired (history first).packet inc tk.sheet
    first.ordered.fit head empty (table w τ) scratch

structure Completed (first : First a target elapsed τ) (s y : State) (events : List Event)
    (div : Heap) (pool : Finset Point) (scratch extra : Refine.Scratch) (total : ℕ) where
  t : State
  sweepCost : ℕ
  constructionCost : ℕ
  sw : Swept w τ (rack w events div) (bands first) (table w τ) s t constructionCost
  price : Price sw sweepCost
  stationary : sw.zs = first.entries.filterMap Entry.stationary
  op : Opposite (K:=RevFamily w τ) (table w τ) (interiorBands (bands first))
  fresh : List (Bool × SiteData)
  heap : Heap
  weave : Woven τ (roof w τ) op sw.zs.reverse sw.edit fresh
  follows : Follows (Publish.order t) fresh
  published : Publish.Published y heap div (w.ext ∪ f₀) sw.zs.reverse sw.edit fresh
    (Emit.collect events []) (paths w div) pool [] I J K G xs
  size : y.size + events.length = t.size + (Emit.collect events []).length
  sweep : (program b).Runs (Refine.packed s scratch) (Refine.packed t extra) sweepCost
      (s.size + slack xs.length (bands first).length)
  posting : publish.Runs t y (publicationCost sw.zs.reverse sw.edit events) t.size
  cost : total = sweepCost + 1 + publicationCost sw.zs.reverse sw.edit events

/-- Reverse construction, forest refinement and physical publication,
starting directly from the decoded, stamped shelf. -/
theorem finish_runs (change : PerturbedEdit I K b p xs J G flip)
    (ok : Marked.Access w τ) (first : First a target elapsed τ) (tk : Shelf first s events div)
    (stream : LocalSearch.Stream (Emit.eventHeap events) (paths w div) pool [] events)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (scratch : Refine.Scratch) :
    ∃ y extra total, (finish b).Runs (Refine.packed s scratch) (Refine.packed y extra) total
      (s.size + slack xs.length (bands first).length) ∧
      Nonempty (Completed first s y events div pool scratch extra total) := by
  obtain ⟨t,e,k,go,i,sw,price,parked⟩ := shelf_runs ok first tk scratch
  obtain ⟨y,h,post,size,op,fresh,weave,follows,pub⟩ := publish_runs change tk sw stream geo
  have both := Routine.seq_runs (Refine.main (port 27)) go (publish.bank_runs e post)
  exact ⟨y,e,_,both.mono le_rfl (max_le le_rfl go.output_size),
    ⟨t,k,i,sw,price,parked,op,fresh,h,weave,follows,pub,size,go,post,rfl⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed
