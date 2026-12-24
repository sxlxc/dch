module

public import DCH.Unified.Merger.PointerBridgeSearch
public import DCH.Unified.Merger.MergerBands.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair
open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Edit Query Applied Contact)
open SymbolicApply (ApplyRegs applyLinearConst applyShortcutsRoutine applyShortcutsRoutine_sound)
open SymbolicCreate (CreateRegs)

structure Ready (q : Query) (pool : Finset Point) (s : Store PtrRegs 10) : Prop where
  ap : q.A.pointsIn pool
  bp : q.B.pointsIn pool
  zp : ∀ p ∈ q.z.points, p ∈ activePool pool
  left : PtrChainStored s.heap q.a q.A (q.jump false)
  right : PtrChainStored s.heap q.b q.B (q.jump true)
  divider : SymSepRow s.heap q.sep q.z
  u : s.reg rU = .ptr (q.a q.start.left.atIndex)
  v : s.reg rV = .ptr (q.b q.start.right.atIndex)
  z : s.reg rZ = .ptr q.sep
  ul : s.reg rULo = (PtrWindow.ofWindow q.a q.A.length q.start.left).loPtr
  uh : s.reg rUHi = (PtrWindow.ofWindow q.a q.A.length q.start.left).hiPtr
  vl : s.reg rVLo = (PtrWindow.ofWindow q.b q.B.length q.start.right).loPtr
  vh : s.reg rVHi = (PtrWindow.ofWindow q.b q.B.length q.start.right).hiPtr
  valid : ∀ᶠ t in levels, ∃ (U V : Finset Point) (a : SearchChain U) (b : SearchChain V),
    q.A.MatchesAt t a ∧ q.B.MatchesAt t b ∧
    (∀ x ∈ U, x.1 < q.z.evalX t) ∧ (∀ x ∈ V, q.z.evalX t < x.1) ∧
    q.z.denomNeZero t ∧ ∃ i j slope,
      BridgeContacts U V (a.node i).point (b.node j).point slope ∧
      q.start.Valid q.A.length q.B.length i j

abbrev R := ApplyRegs + PtrRegs
def search : Routine R 10 := Banks.join applyShortcutsRoutine ptrBridgeSearchRoutine rOut
def work (e : Edit) (r : SearchResult) :=
  applyLinearConst * (e.patch.length+1) + 1 + (ptrSearchStepClock*r.tests + ptrSearchInitClock)

structure Found (e : Edit) (q : Query) (h : Rows 10) (v : Store R 10) (r : SearchResult) : Prop where
  heap : v.heap = e.heap h
  hit : symBridgeLoop q.A q.B q.z q.jump (q.start.size+1) q.start = some r
  left : v.reg (Banks.right ApplyRegs PtrRegs rU) = .ptr (q.a r.final.left.atIndex)
  right : v.reg (Banks.right ApplyRegs PtrRegs rV) = .ptr (q.b r.final.right.atIndex)
  once : r.departures.Nodup
  tests : r.tests = r.departures.length+1
  geometry : ∀ᶠ t in levels, Applied e h v.heap t ∧ Update.Contact q r t

theorem search_runs {e : Edit} {q : Query} {pool : Finset Point}
    {s : Store ApplyRegs 10} {b : Fin PtrRegs → Word}
    (edit : e.Ready pool s) (query : Ready q pool ⟨b,e.heap s.heap⟩) :
    ∃ v r, search.Runs (Banks.store s.reg b s.heap) v (work e r) s.size ∧ Found e q s.heap v r := by
  obtain ⟨u,go,hu,apply⟩ := applyShortcutsRoutine_sound pool s e.patch e.c0 e.c1 e.c2
    e.retired e.hdr edit.points edit.candidates edit.first edit.old edit.header edit.left
    edit.mid edit.right edit.rows edit.unique edit.owns edit.dis edit.away edit.outside edit.bound
  change u.heap = e.heap s.heap at hu
  rw [← hu] at query
  obtain ⟨r,t,hit,run,heap,left,right,_,_,geom⟩ := ptrBridgeSearchRoutine_sound_uniform
    pool q.A q.B q.z q.jump query.ap query.bp query.zp q.a q.b q.sep ⟨b,u.heap⟩
    query.left query.right query.divider _ q.start (Nat.lt_succ_self _) query.u query.v
    query.z query.ul query.uh query.vl query.vh query.valid
  obtain ⟨z,⟨U,V,a,c,ha,hc,l,d,den,i,j,m,h,ok⟩,sound⟩ := (query.valid.and geom).exists
  have valid := (sound a c ha hc l d den h ok).1
  change t.heap = u.heap at heap
  have le := go.output_size
  refine ⟨_,r,(Banks.runs rOut go run).mono le_rfl (max_le le_rfl le),
    heap.trans hu,hit,(Banks.right_reg ..).trans left,(Banks.right_reg ..).trans right,
    valid.once,valid.tests,?_⟩
  change ∀ᶠ z in levels, Applied e s.heap t.heap z ∧ Update.Contact q r z
  rw [heap]
  exact apply.and geom


end Repair

end DCH.Unified.Merger.PhysMergerImpl
