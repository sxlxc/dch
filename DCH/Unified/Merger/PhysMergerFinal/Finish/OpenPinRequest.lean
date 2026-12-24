module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic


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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


variable {u₀ u₁ : SiteData} {ln : Line} {yl : List SiteData}

def West (rows : List SiteData) (a b s : Word) :=
  (rows = [] ∧ s = .nil ∧ a = .nil ∧ b = .nil) ∨
  ∃ z u ln, rows = [z,u] ∧ u.hi.kind = .equality ∧ ln ∈ u.hi.line ∧
    a = .ptr z.addr ∧ b = .ptr u.addr ∧ s = .ptr ln.b.addr

def East (rows : List SiteData) (a b s : Word) :=
  (rows = [] ∧ s = .nil ∧ a = .nil ∧ b = .nil) ∨
  ∃ z u ln, rows = [z,u] ∧ z.lo.kind = .equality ∧ ln ∈ z.lo.line ∧
    a = .ptr z.addr ∧ b = .ptr u.addr ∧ s = .ptr ln.b.addr

structure Request (r : Signals) (left right : List SiteData) : Prop where
  flag : r 2 ≠ .nil
  low : West left (r 3) (r 4) (r 5)
  high : East right (r 6) (r 7) (r 8)

structure Detached (x y : Data) (h g k : Heap) (gone : List SiteData) : Prop where
  mask : GraphRows.PinsOnly y g k
  writes : Wiped g k gone
  clear : ∀ v ∈ x.all, ∀ row, h.lookup v.cache = some row → ∀ z ∈ gone,
    row 8 = .ptr z.addr → ∀ s, k.lookup v.cache = some s → s 8 ≠ .ptr z.addr

structure Segment (x y : Data) (h g : Heap) (east : Bool) (gone : List SiteData)
    (a b s : Word) (vs : List Loc) : Prop where
  route : Route y g east vs
  start : s = Ends.first vs
  valid : (a = .nil ∨ ∃ y ∈ gone, a = .ptr y.addr) ∧ (b = .nil ∨ ∃ y ∈ gone, b = .ptr y.addr)
  hit : ∀ v ∈ x.all, ∀ row, h.lookup v.cache = some row → ∀ z ∈ gone, row 8 = .ptr z.addr →
    v.cache ∈ (vs.take capacity).map Loc.cache ∧ (Word.ptr z.addr = a ∨ Word.ptr z.addr = b)

variable {y : Data} {east : Bool} {a₀ a₁ s₀ : Word} {vs : List Loc}

theorem inactive_side {east : Bool} :
    Segment x y h g east [] .nil .nil .nil [] := by
  refine ⟨⟨by simp,?_⟩,rfl,by simp,by simp⟩
  intro k u f p sp l v r eq
  simp at eq

theorem Segment.applied (seg : Segment x y h g east yl a₀ a₁ s₀ vs) :
    Detached x y h g (after vs a₀ a₁ g) yl := by
  refine ⟨pins seg.route _,wipe vs seg.valid,?_⟩
  intro v mv row rd z mz ptr s lk
  obtain ⟨hit,tag⟩ := seg.hit v mv row rd z mz ptr
  obtain ⟨v',mem,eq⟩ := List.mem_map.mp hit
  have live := (seg.route.live v' (List.mem_of_mem_take mem)).2
  rw [eq] at live
  obtain ⟨r,rr⟩ := Finmap.mem_iff.mp live
  exact cleared rr hit tag lk

theorem Segment.later (seg : Segment x y h g east yl a₀ a₁ s₀ vs)
    (p : GraphRows.PinsOnly y g before) : Segment x y h before east yl a₀ a₁ s₀ vs :=
  ⟨seg.route.later p,seg.start,seg.valid,seg.hit⟩

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
