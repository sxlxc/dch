module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinSeeds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinAccess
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


variable {F : Loc → Loc} {base : Heap} {y : Data} {i : ℕ}
  {l r : List Loc} {s : Line}

structure Map (x y : Data) (d : Bool) (F : Loc → Loc) : Prop where
  lane : y.lane (!d) = (x.lane (!d)).map F
  keep : ∀ v ∈ x.lane (!d), (F v).shortcut = v.shortcut
  vis : ∀ v ∈ x.lane (!d), Enabled x v ↔ Enabled y (F v)
  nd : (y.lane (!d)).Nodup
  addr : ∀ v, (F v).addr = v.addr
  cache : ∀ v, (F v).cache = v.cache

theorem mapping (old : Graph x root g) (gr : Graph y i base) (lane : y.lane (!d) = (x.lane (!d)).map F)
    (keep : ∀ v ∈ x.lane (!d), (F v).shortcut = v.shortcut)
    (addr : ∀ v, (F v).addr = v.addr) (cache : ∀ v, (F v).cache = v.cache)
    (nd : (y.lane (!d)).Nodup) : Map x y d F := by
  refine ⟨lane,keep,?_,nd,addr,cache⟩
  intro v mv
  exact common_start old gr (d:=!d) (r:=[]) (r':=[]) (by simp) (by simpa using lane) keep mv

theorem Map.filtered (m : Map x y d F) (sub : l ⊆ x.lane (!d)) :
    (l.filter (visible x)).map F = (l.map F).filter (visible y) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro v mv
  simp [visible,m.vis _ (sub mv)]

theorem Map.lifted (m : Map x y d F) (pair : Pair x d s)
    (at_ : x.lane (!d) = l ++ s.a::s.b::r) :
    y.lane (!d) = l.map F ++ F s.a::F s.b::r.map F ∧
      ¬SpineFront.Sheltered (y.lane (!d)) (F s.a) ∧
      ¬SpineFront.Sheltered (y.lane (!d)) (F s.b) := by
  have cut : y.lane (!d) = l.map F ++ F s.a::F s.b::r.map F := by simp [m.lane,at_]
  have sep : (F s.a).shortcut = none ∨ (F s.a).shortcut ≠ (F s.b).shortcut := by
    rw [m.keep _ pair.1.mem.1,m.keep _ pair.1.mem.2]
    exact pair.2
  refine ⟨cut,?_,?_⟩
  · intro bad
    obtain ⟨ne,_,z,_,e,_,_,_,eq⟩ := bad.neighbors m.nd cut
    have id : F s.b = z := Option.some.inj e
    subst z
    exact sep.elim ne fun ne => ne eq.symm
  intro bad
  have atB : y.lane (!d) = (l.map F ++ [F s.a]) ++ F s.b::r.map F := by simpa using cut
  obtain ⟨_,w,_,e,_,ne,_,eq,_⟩ := bad.neighbors m.nd atB
  rw [List.getLast?_concat] at e
  cases Option.some.inj e
  exact sep.elim ne fun ng => ng eq

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
