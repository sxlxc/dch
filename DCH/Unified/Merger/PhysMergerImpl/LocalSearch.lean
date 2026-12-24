module

public import DCH.Unified.Merger.PhysMergerImpl.LocalChains
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open MergerBands SymbolicBridgeSearch

namespace Interval
variable {h : Rows 10} (u v : Interval h)

def ends (a : Fin 16 → Word) : Fin 16 → Word :=
  Function.update (Function.update a 0 (.ptr u.first)) 1 (.ptr u.last)

def startRegs (q : Update.Query) (b : Fin PtrRegs → Word) : Fin PtrRegs → Word :=
  let L := PtrWindow.ofWindow q.a q.A.length q.start.left
  let R := PtrWindow.ofWindow q.b q.B.length q.start.right
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update b rU (.ptr (q.a q.start.left.atIndex)))
    rV (.ptr (q.b q.start.right.atIndex))) rZ (.ptr q.sep)) rULo L.loPtr) rUHi L.hiPtr)
    rVLo R.loPtr) rVHi R.hiPtr

theorem search_runs (a b : Fin 16 → Word) (c : Fin PtrRegs → Word)
    {z : SymSep} {sep : ℕ} {start : SearchPosition} {pool : Finset Point}
    (dis : u.apart v) (left : u.model.pointsIn pool) (right : v.model.pointsIn pool)
    (zs : ∀ p ∈ z.points, p ∈ activePool pool)
    (divider : SymSepRow (u.heap v) sep z)
    (valid : ∀ᶠ t in levels, ∃ (U V : Finset Point) (l : SearchChain U) (r : SearchChain V),
      u.model.MatchesAt t l ∧ v.model.MatchesAt t r ∧
      (∀ x ∈ U, x.1 < z.evalX t) ∧ (∀ x ∈ V, z.evalX t < x.1) ∧
      z.denomNeZero t ∧ ∃ i j slope,
        BridgeContacts U V (l.node i).point (r.node j).point slope ∧
        start.Valid u.n v.n i j) :
    let q := u.query v z sep start
    ∃ (a' b' : Fin 16 → Word) (t : Store PtrRegs 10) (ans : SearchResult),
      segmentSearch.Runs (Banks.store (u.ends a)
        (Banks.store (v.ends b) (startRegs q c) h).reg h)
        (Banks.store a' (Banks.store b' t.reg h).reg h)
        (Phase.ticks ans + 28) h.keys.card ∧ Phase.Hit q t ans := by
  intro q
  obtain ⟨l,r⟩ := u.chains v dis
  have ready : Repair.Ready q pool ⟨startRegs q c,u.heap v⟩ := by
    refine ⟨left,right,zs,l,r,divider,?_,?_,?_,?_,?_,?_,?_,valid⟩ <;>
      simp +decide [startRegs,rU,rV,rZ,rULo,rUHi,rVLo,rVHi]
  have lo (p : Interval h) : p.lo < p.A.length := by have := p.bound;have := p.pos;omega
  have hi (p : Interval h) : p.lo+(p.n-1) < p.A.length := by have := p.bound;have := p.pos;omega
  exact segmentSearch_runs (a:=u.ends a) (b:=v.ends b)
    (by simp [ends,first]) (by simp [ends,last]) (by simp [ends,first]) (by simp [ends,last])
    (u.stored.nodeRow _ (lo u)) (u.stored.nodeRow _ (hi u))
    (v.stored.nodeRow _ (lo v)) (v.stored.nodeRow _ (hi v)) ready

end Interval

end Link

end DCH.Unified.Merger.PhysMergerImpl
