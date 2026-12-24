module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckFrame
import Mathlib.Tactic

/-! Survivors of the two shortcut edits have the same addresses and copy links as the edited list. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out}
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

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Retiring
variable {z t : Cut}

def DeckView (a' : Body q c) (x : Data) : Prop := ∀ d,
    x.cuts d = Outlook.remaining a'.join.t.heap job q.selected.ls q.selected.rs d

theorem DeckView.order (view : DeckView a' x) (old : SpineFront.HistoricalTips job.x I K b) (d : Bool) :
    (x.cuts d).map Outlook.cutCode = (cutsOf q d).fresh.map Outlook.cutCode := by
  rw [view d]
  cases d
  · exact Outlook.ordered_cuts old q.selected.choice.lo q.selected.choice.hi
      q.selected.choice.west_ _
  · exact Outlook.ordered_cuts old q.selected.choice.lo q.selected.choice.hi
      q.selected.choice.east_ _

theorem DeckView.key (view : DeckView a' x) (old : SpineFront.HistoricalTips job.x I K b)
    (mc : z ∈ x.cuts d) :
    ∃ t ∈ (cutsOf q d).fresh, t.addr = z.addr ∧ t.left.cache = z.left.cache ∧
      t.right.cache = z.right.cache := by
  have m : Outlook.cutCode z ∈ (x.cuts d).map Outlook.cutCode := List.mem_map_of_mem mc
  rw [view.order old d] at m
  obtain ⟨t,mem,h⟩ := List.mem_map.mp m
  exact ⟨t,mem,by simpa [Outlook.cutCode] using h⟩

theorem CutShape.transfer {r l : TieBookWrapper.Row} {ids : List ℕ}
    (shape : CutShape r t ids) (A : t.addr = z.addr) (L : t.left.cache = z.left.cache)
    (R : t.right.cache = z.right.cache) (same : ∀ j, DeckField j → l j = r j) :
    CutShape l z ids := by
  rw [CutShape,←A,←L,←R,same 0 (by left;decide),same 1 (by left;decide),
    same 2 (by left;decide),same 7 (by unfold DeckField;decide)]
  exact shape

theorem Replayed.indexed_cut (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (view : DeckView a' x) (old : SpineFront.HistoricalTips job.x I K b) (mc : z ∈ x.cuts d) :
    ∃ l, a'.join.t.heap.lookup z.addr = some l ∧ CutShape l z ((x.cuts d).map Cut.addr) := by
  obtain ⟨t,mem,A,L,R⟩ := view.key old mc
  obtain ⟨_,_,eq,o,o'⟩ := replay.data.projection.cut _ _ mc
  rw [eq,←A] at o o'
  obtain ⟨r,lk,shape⟩ := (a'.base_cut actual edit mem o o').shape
  have ord := congrArg (List.map Prod.fst) (view.order old d)
  rw [List.map_map,List.map_map] at ord
  change (x.cuts d).map Cut.addr = (cutsOf q d).fresh.map Cut.addr at ord
  rw [←ord] at shape
  obtain ⟨us,vs,done,eq⟩ := replay.written
  have m : z.addr ∈ (x.cuts false ++ x.cuts true).map Cut.addr :=
    List.mem_map_of_mem (Cut.both mc)
  have same (j : Fin 10) (low : DeckField j) : DisjointCoreCreate.Incident.Read a'.join.t.heap z.addr j (r j) := by
    rw [eq]
    apply replay.context.cut_field done (.inl m) (decide_eq_true m) low
    have rd : a'.run.base.lookup z.addr = some r := by rw [←A];exact lk
    obtain ⟨u,hit,same⟩ := a'.run.wash.edit.read _ _ rd
    refine ⟨u,hit,?_⟩
    rw [same,ite_eq_right]
    rintro (⟨a,eq,field,_⟩|⟨a,eq,field,_⟩)
    · change (Old.entry a'.join.book a).2.1 = .ptr z.addr at eq
      change j ∈ Finish.Margin.fields (Old.entry a'.join.book a).2.2 at field
      rcases replay.coverage.route a with no|⟨d,v,_,target,tag⟩
      · rw [no] at eq;contradiction
      rw [tag,Word.ptr.inj (target.symm.trans eq),
        (replay.context.pins.cut _ (Cut.both mc)).2.2] at field
      have err : ∀ i : Fin 10, DeckField i → i ∉ ([3,4,5,6] : List (Fin 10)) := by unfold DeckField;decide
      exact err j low (by simpa [Finish.Margin.fields,TieBookWrapper.bit] using field)
    have err : ∀ i : Fin 10, DeckField i → i ∉ ([4,5] : List (Fin 10)) := by unfold DeckField;decide
    exact err j low field
  obtain ⟨l,rd,_⟩ := same 0 (by left;decide)
  refine ⟨l,rd,CutShape.transfer shape A L R ?_⟩
  intro j low
  obtain ⟨s,hit,e⟩ := same j low
  exact (Option.some.inj (rd.symm.trans hit)) ▸ e

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
