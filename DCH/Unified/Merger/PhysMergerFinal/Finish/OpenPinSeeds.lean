module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinEdge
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


variable {l : Line}

theorem low (gr : Graph x root g) (model : Cross.Model t A I x c)
    (mz : z ∈ spine x) (side : z.polarity = d) (kind : z.lo.kind = .equality)
    (ml : l ∈ z.lo.line) : Seed x d t l (c.lo z) := by
  have pl := model.plain mz side
  obtain ⟨a,q,match_,other⟩ := Pin.matches_of_mem model.cert model.pad.legal pl
  have ref := model.shape.bounds (!d)
  rw [Bool.not_not] at ref
  have lo := (ref z pl _ _ match_ other).1
  cases a with
  | selected k => exact Kind.noConfusion (kind.symm.trans match_.1)
  | equality i =>
    obtain ⟨_,_,line,ls,adj,seg⟩ := match_
    have same := Option.some.inj ((show z.lo.line = some line from ls).symm.trans ml)
    subst line
    obtain ⟨a,b,_⟩ := (stored gr mz).1.2.2 _ ml
    rw [lo]
    exact seed gr model a b adj seg

theorem high (gr : Graph x root g) (model : Cross.Model t A I x c)
    (mz : z ∈ spine x) (side : z.polarity = d) (kind : z.hi.kind = .equality)
    (ml : l ∈ z.hi.line) : Seed x d t l (c.hi z) := by
  have pl := model.plain mz side
  obtain ⟨a,q,other,match_⟩ := Pin.matches_of_mem model.cert model.pad.legal pl
  have ref := model.shape.bounds (!d)
  rw [Bool.not_not] at ref
  have hi := (ref z pl _ _ other match_).2
  cases q with
  | selected k => exact Kind.noConfusion (kind.symm.trans match_.1)
  | equality i =>
    obtain ⟨_,_,line,ls,adj,seg⟩ := match_
    have same := Option.some.inj ((show z.hi.line = some line from ls).symm.trans ml)
    subst line
    obtain ⟨a,b,_⟩ := (stored gr mz).2.2.2 _ ml
    rw [hi]
    exact seed gr model a b adj seg

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
