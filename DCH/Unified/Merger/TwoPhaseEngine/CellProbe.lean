module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateTop
public import DCH.Unified.Merger.TwoPhaseEngine.CellTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

structure Job (S T : Finset Point) (H : Finset Shortcut) where
  z : SiteData
  a : SiteEnd S T H
  d : SiteEnd S T H
  state : PayloadState S

variable {j : Job S T H}

def Job.budget (j : Job S T H) := probeBudget S j.a.point.1 j.d.point.1

def Job.cap (j : Job S T H) (s : State) :=
  if j.z.handle = .nil then s.size else s.size + 6 + fastSplitter.C * (1 + j.z.entries.length)

structure Source (x : Data) (sd : Bool) (τ : Params) (s : State) (j : Job S T H)
    (w : Word) (g : Heap) (n : ℕ) : Prop where
  head : s.reg (port 0) = .ptr j.z.addr
  zero : saved s (arg 9) = .nil
  tail : ∀ i, w = .ptr i → i ∈ g.erase j.z.addr
  ord : j.a.Ordered j.d
  rows : SliceRows j.a.point j.d.point j.state.rows
  points : j.z.inner.map (Loc.eval τ) = j.state.rows.items.map SiteInput.p
  lo : j.z.lo.matches τ false j.a
  hi : j.z.hi.matches τ true j.d
  nd : j.z.ids.Nodup
  plain : j.z.owner = none
  lines : ∀ l, l ∈ j.z.lo.line ∨ l ∈ j.z.hi.line → g.lookup l.addr = some (lineRow l)
  orient : DisjointCoreTwoPhase.Oriented x sd [j.z]
  fields : ∃ p q l r a b lane ls rs, ∃ c : ProtectedColoring j.z.entries.length,
    s.heap.lookup j.z.addr = some (siteRow j.z p q l r w) ∧
    s.heap.lookup j.z.lo.addr = some (boundRow j.z.lo a) ∧
    s.heap.lookup j.z.hi.addr = some (boundRow j.z.hi b) ∧
    (∀ u, Dispatch.Popped (Phase.ready s w) u j.z p q l r w →
      Access.Frame u lane j.z p q l r w g) ∧
    ExactColors (z:=j.z) j.state.rows.items j.a.redExit j.d.blueExit c ∧ Shrinking j.z c ∧
    SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine j.z.lo))
      (Shadow.lineWord (facingLine j.z.hi)) j.z.entries c ∧
    Direct.Cursors (g.erase j.z.addr) l r ls rs ∧
    (∀ v ∈ j.z.inner, ∃ i k, ShadowNeighbors lane v (some i) (some k)) ∧
    (lane = x.lane sd ∨ j.z.inner = []) ∧ ls.length + rs.length = n

def testProbe : Machine := ifEq (port 6) (slot (arg 1)) (probeBranch true) (probeBranch false)
def emptyPause : Machine := .seq (port 27) (rClear (port 0)) (.seq (port 27) Archive.pause
  (.seq (port 27) saveHeader (rCopy (slot (arg 8)) (port 0))))
def popProbe : Machine := .seq (port 27) popCandidate
  (ifEq (port 7) (slot (arg 9)) emptyPause testProbe)

theorem test_runs {z : SiteData} {p q l r : Word}
    (pop : Dispatch.Popped s u z p q l r w)
    (closed : saved u (arg 1) = {z with closed := true}.flags)
    (go : (probeBranch z.closed).Runs u t k limit) :
    testProbe.Runs u t (k+1) limit := by
  have flags : u.reg (port 6) = z.flags := pop.flags
  have reg : u.reg (slot (arg 1)) = _ := closed
  cases eq : z.closed
  · rw [eq] at go
    refine (ifEq_false ?_ go).mono le_rfl (max_le go.input_size le_rfl)
    rw [flags,reg]
    intro h
    have e := congrArg (fun a => Dispatch.closedBit a Dispatch.modes) h
    simp only [Dispatch.closedBit_flags,eq] at e
    contradiction
  rw [eq] at go
  refine (ifEq_true ?_ go).mono le_rfl (max_le go.input_size le_rfl)
  rw [flags,reg,←eq]

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
