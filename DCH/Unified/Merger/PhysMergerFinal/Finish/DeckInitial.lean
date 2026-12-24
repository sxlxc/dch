module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneBlank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckLinks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckIndex
import Mathlib.Tactic

/-! Replay an empty replacement on surviving shortcut cells and their two point copies. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


namespace Retiring

def selectedCuts (l : Choice job false) (r : Choice job true) : ∀ d, Choice job d
  | false => l
  | true => r

def Choice.fresh (z : Choice job d) := z.left ++ z.right

structure CutRead (h : Heap) (ids : List ℕ) (c : Cut) : Prop where
  shape : ∃ row, h.lookup c.addr = some row ∧ CutShape row c ids
  left : h.lookup c.left.cache = some (cutPointRow c.left.point)
  right : h.lookup c.right.cache = some (cutPointRow c.right.point)

theorem Choice.before (z : Choice job d) (mc : c ∈ z.fresh) : c ∈ surviving job d := by
  rw [z.pieces]
  simp [Choice.fresh] at mc ⊢;tauto

theorem cut_distinct (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : c ∈ surviving job d) : c.ids.Nodup ∧ root ∉ c.ids := by
  obtain ⟨_,deck,_⟩ := surviving_shadow actual edit d
  obtain ⟨l,r,eq⟩ := List.append_of_mem mc
  have nd := deck.distinct
  simp only [eq,List.flatMap_append,List.flatMap_cons,List.nodup_cons,List.nodup_append,
    List.mem_append,not_or] at nd
  exact ⟨nd.2.2.1.1,nd.1.2.1⟩

theorem CutShape.move {a : Row} {ns} (shape : CutShape r c ns)
    (fields : ∀ j, Indexing.DeckField j → a j = r j) : CutShape a c ns := by
  unfold CutShape
  rw [fields 0 (by unfold Indexing.DeckField;decide),fields 1 (by unfold Indexing.DeckField;decide),
    fields 2 (by unfold Indexing.DeckField;decide),fields 7 (by unfold Indexing.DeckField;decide)]
  exact shape

end Retiring

namespace WiredBatch

variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ left right run



theorem survived (clean : CutUndo.Cleaned job (ls 5) (rt 5) finalHeap k)
    (mc : c ∈ (selectedCuts low_ high_ d).fresh)
    (no : Word.ptr c.addr ≠ ls 5) (no' : Word.ptr c.addr ≠ rt 5) :
    CutRead k (((selectedCuts low_ high_ d).fresh).map Cut.addr) c := by
  have survive := Choice.before _ mc
  have distinct := (cut_distinct actual edit survive).1
  simp only [Cut.ids,List.nodup_cons,List.mem_cons,not_or] at distinct
  have read {i r} (mi : i ∈ c.ids) (rd : job.ext.lookup i = some r) :
      finalHeap.lookup i = some (rewriteCut (selectedCuts low_ high_ d).entry i r) := by
    rw [batch.retained actual edit w₀ e₀ left right run survive no no' mi rd]
    cases d
    · rw [rewrite_keep high_ survive mi (.inr (by decide))];rfl
    rw [rewrite_keep low_ survive mi (.inr (by decide))];rfl
  have copy {i r} (mi : i ∈ c.ids) (e : i ≠ c.addr) (rd : job.ext.lookup i = some r) :
      k.lookup i = some r := by
    rw [clean.content survive mi e,read mi rd,rewrite_keep _ survive mi (.inl e)]
  obtain ⟨low,high⟩ := surviving_definitions job d _ survive
  refine ⟨?_,copy (by simp [Cut.ids]) (Ne.symm distinct.1.1) low,
    copy (by simp [Cut.ids]) (Ne.symm distinct.1.2.1) high⟩
  obtain ⟨r,rd,shape⟩ := (selectedCuts low_ high_ d).shape actual edit mc
  obtain ⟨_,lk,fields⟩ := clean.read _ _ (read List.mem_cons_self rd)
  refine ⟨_,lk,shape.move ?_⟩
  intro j hj
  rw [fields,ite_eq_right]
  intro h
  have m := h.2.1
  unfold Indexing.DeckField at hj
  simp +decide [siteFields] at m
  omega

end WiredBatch
end DCH.Unified.Merger.PhysMergerFinal.Finish
