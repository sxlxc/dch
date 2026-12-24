module

public import DCH.Unified.Merger.PhysMergerImpl.Dual
public import DCH.Unified.Merger.PhysMergerImpl.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Phase
open SymbolicApply SplitterIO MergerCharges
open Splitter (physSplitter values firstPtr)
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Color (port)


open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Query)

theorem extend_ready {q : Query} {pool : Finset Point} {b : Fin PtrRegs → Word} {f g : Rows 10}
    (ready : Repair.Ready q pool ⟨b,f⟩) (inc : Seed.Contains f g) :
    Repair.Ready q pool ⟨b,g⟩ := by
  refine ⟨ready.ap,ready.bp,ready.zp,
    ⟨ready.left.toLayout,fun i m => inc _ _ (ready.left.nodeRow i m)⟩,
    ⟨ready.right.toLayout,fun i m => inc _ _ (ready.right.nodeRow i m)⟩,?_,
    ready.u,ready.v,ready.z,ready.ul,ready.uh,ready.vl,ready.vh,ready.valid⟩
  have point {i p} (r : SymbolicBridgeSearch.TaggedPointRow f i p) : SymbolicBridgeSearch.TaggedPointRow g i p := by
    obtain ⟨v,lk,t⟩ := r
    exact ⟨v,inc _ _ lk,t⟩
  have sep : SymSepRow f q.sep q.z := ready.divider
  change SymSepRow g q.sep q.z
  generalize q.z = z at sep ⊢
  cases z with
  | point =>
    obtain ⟨v,lk,u,y,t⟩ := sep
    exact ⟨v,inc _ _ lk,u,y,point t⟩
  | meet =>
    obtain ⟨v,lk,u,y,z,w,t,a,b,c,d⟩ := sep
    exact ⟨v,inc _ _ lk,u,y,z,w,t,point a,point b,point c,point d⟩

structure Hit (q : Query) (s : Store PtrRegs 10) (r : SearchResult) : Prop where
  loop : symBridgeLoop q.A q.B q.z q.jump (q.start.size+1) q.start = some r
  left : s.reg rU = .ptr (q.a r.final.left.atIndex)
  right : s.reg rV = .ptr (q.b r.final.right.atIndex)
  once : r.departures.Nodup
  tests : r.tests = r.departures.length+1
  geometry : ∀ᶠ t in levels, Update.Contact q r t

def ticks (r : SearchResult) := ptrSearchStepClock*r.tests + ptrSearchInitClock

theorem hit_runs {q : Query} {pool : Finset Point} {s : Store PtrRegs 10}
    (a : Repair.Ready q pool s) :
    ∃ t r, ptrBridgeSearchRoutine.Runs s t (ticks r) s.size ∧ t.heap = s.heap ∧ Hit q t r := by
  obtain ⟨r,t,hit,run,heap,left,right,_,_,geom⟩ := ptrBridgeSearchRoutine_sound_uniform
    pool q.A q.B q.z q.jump a.ap a.bp a.zp q.a q.b q.sep s
    a.left a.right a.divider _ q.start (Nat.lt_succ_self _) a.u a.v
    a.z a.ul a.uh a.vl a.vh a.valid
  obtain ⟨z,⟨U,V,m,c,ha,hc,l,d,den,i,j,w,h,ok⟩,sound⟩ := (a.valid.and geom).exists
  have valid := (sound m c ha hc l d den h ok).1
  exact ⟨t,r,run,heap,hit,left,right,valid.once,valid.tests,geom⟩

end Phase

end DCH.Unified.Merger.PhysMergerImpl
