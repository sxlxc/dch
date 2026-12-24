module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinMap
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinInside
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


variable {F : Loc → Loc} {y : Data} {lo hi : ℝ} {ln : Line}

structure Reach (x y : Data) (d : Bool) (t : Params) (lo hi : ℝ)
    (h : Heap) (east : Bool) (ln : Line) (vs : List Loc) : Prop where
  route : Route y h east vs
  initial : Ends.first vs = .ptr ln.b.addr
  cover : ∀ v ∈ x.lane (!d), Enabled x v → (v.eval t).1 ∈ Ico lo hi →
    v.cache ∈ (vs.take capacity).map Loc.cache

theorem Map.saved (m : Map x y d F) {vs : List Loc} (mv : v ∈ vs.take capacity) :
    v.cache ∈ ((vs.map F).take capacity).map Loc.cache := by
  rw [←List.map_take]
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem mv,m.cache _⟩

theorem Map.eastward (m : Map x y d F) (linked : Linked y g (!d))
    (small : Span x d t lo hi) (start : Seed x d t ln lo) :
    ∃ vs, Reach x y d t lo hi g true ln vs := by
  obtain ⟨l,r,at_⟩ := start.pair.1
  have cut : x.lane (!d) = (l++[ln.a]) ++ ln.b::r := by simpa using at_
  obtain ⟨now,_,safe⟩ := m.lifted start.pair at_
  have cur : y.lane (!d) = (l.map F ++ [F ln.a]) ++ F ln.b::r.map F := by simpa using now
  refine ⟨(ln.b :: r.filter (visible x)).map F,?_,?_,?_⟩
  · have sub : r ⊆ x.lane (!d) := by intro u mu; simp [at_,mu]
    rw [List.map_cons,m.filtered sub]
    exact linked.eastward cur safe
  · exact congrArg Word.ptr (m.addr _)
  exact fun _ mv en pos => m.saved (east_mem small cut start.after (start.before _ mv pos.1) mv en pos)

theorem Map.westward (m : Map x y d F) (linked : Linked y g (!d))
    (small : Span x d t lo hi) (start : Seed x d t ln hi) :
    ∃ vs, Reach x y d t lo hi g false ln vs := by
  obtain ⟨l,r,at_⟩ := start.pair.1
  have cut : x.lane (!d) = (l++[ln.a]) ++ ln.b::r := by simpa using at_
  obtain ⟨now,safe,_⟩ := m.lifted start.pair at_
  refine ⟨(ln.b :: ((l++[ln.a]).filter (visible x)).reverse).map F,?_,?_,?_⟩
  · have sub : l ++ [ln.a] ⊆ x.lane (!d) := by intro u mu;rw [cut]; exact List.mem_append_left _ mu
    rw [List.map_cons,List.map_reverse,m.filtered sub,List.map_append,List.map_singleton]
    exact linked.west now safe
  · exact congrArg Word.ptr (m.addr _)
  exact fun _ mv en pos => m.saved (west_mem small cut start.after start.before mv en pos)

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
