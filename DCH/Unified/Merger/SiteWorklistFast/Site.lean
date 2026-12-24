module
public import DCH.Unified.Merger.SiteWorklist
public import DCH.Unified.Merger.SplitterFast
public import DCH.Unified.Merger.MergerCharges.Trees
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

/-- Share the geometric descriptor. Only the interpretation of its ghost potential changes. -/
abbrev FastSite := Site
def fastPhi (x : FastSite) := x.phi
def fastReserve (xs : List FastSite) := (xs.map fastPhi).sum

def Owns (x : FastSite) (h : Rows 10) : Prop :=
  if x.cell.closed then
    ∃ c, fastSplitter.closed x.cell.splitterHandle x.inner c x.phi h
  else
    ∃ p, Rep x.cell.splitterHandle x.cell.first x.cell.last x.inner p h ∧
      x.phi = fastSplitter.openPhi x.inner p

inductive FastWorklistRep (frame : Rows 10) : Word → List FastSite → Rows 10 → Prop
  | nil : FastWorklistRep frame .nil [] frame
  | cons {i x xs tree rest}
      (one : Owns x tree) (tail : FastWorklistRep frame x.cell.nextSite xs rest)
      (sep : tree.Disjoint rest) (fresh : i ∉ tree ∪ rest) :
      FastWorklistRep frame (.ptr i) (x::xs) ((tree ∪ rest).insert i x.cell.row)


def rate := 1+cost
def spaceRate := fastSplitter.C+1+fastSplitter.C
def room (x : Site) := fastSplitter.C * weight x

def childR (x : Site) (i : ℕ) (v : Projection) (s : State) (q : ℕ) : Site :=
  ⟨⟨x.cell.nextSite,v.bound,x.cell.rightBound,v.after,x.cell.outerTail,x.cell.polarity,
    false,s.reg 7,s.reg 8,s.reg 9⟩,x.inner.drop (i-1),fastSplitter.openPhi (x.inner.drop (i-1)) q,true,x.rightUsed⟩

def childL (x : Site) (i : ℕ) (v : Projection) (s : State) (p j : ℕ) : Site :=
  ⟨⟨.ptr j,x.cell.leftBound,v.bound,x.cell.outerHead,v.before,x.cell.polarity,
    false,s.reg 0,s.reg 24,s.reg 25⟩,x.inner.take i,fastSplitter.openPhi (x.inner.take i) p,x.leftUsed,true⟩

end DCH.Unified.Merger.SiteWorklistFast
