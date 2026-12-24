module
public import DCH.Unified.Merger.SpineCore.GuardRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
open Cross (Stu Model)
open DisjointCoreFront (Across)
variable {τ : Params} {A I : Inputs} {x : Data} {b d mid rev halt : Bool}
  {c : Columns} {z : SiteData} {query : Point} {l r : List SiteData} {w : Word} {n : ℕ}
open ArchivePath (State Port)
variable {s t : State} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {cur : Word}
variable {save : Reserve}

def compareAt (mid d rev : Bool) : Prog :=
  (Compare.routine d (useRay mid rev) (direction mid d)).bank 108

def cost (mid d rev : Bool) := (Compare.probe d (useRay mid rev) (direction mid d)).cost

theorem dispatch (wld : World x τ A h) (sp : Split s.heap h f)
    (mz : z ∈ spine x) (mv : v ∈ x.lane b) (input : Cursor s v save (.ptr z.addr))
    (test : Test τ A b mid d (v.eval τ) z halt rev) :
    ∃ u t, ((prepare d).toRoutine 19).Runs s u 16 s.size ∧
      (Comparison.equal 1 2).target u = some rev ∧
      (compareAt mid d rev).Runs u t (cost mid d rev) u.size ∧ t.heap = s.heap ∧
      Cursor t v save (.ptr z.addr) ∧ t.reg 14 = Shadow.bit (halt != mid) := by
  obtain ⟨root,base,g,tab,I,c,live,ov,m⟩ := wld.data
  obtain ⟨side,H,e,me,sideEq,val⟩ := test
  obtain ⟨u,pre,heap,now,ptr,arg,one,two⟩ := prepare_runs live ov sp mz (inAll mv) input d
  have mb : Pin.edge d z ∈ [z.lo,z.hi] := by cases d <;> simp [Pin.edge]
  have mem := (spine_scan x).sub mz
  have vs := vertex_side m live.graph ((Compare.viewAccess live ov.toMask sp).bound _ mem _ mb).2.1 me
  have branch : (Comparison.equal 1 2).target u = some rev := by
    rw [←sideEq]
    simp only [Comparison.target,one,two,vs,DisjointCoreFront.lane_side live.graph mv]
    cases side <;> cases b <;> simp [TieBookWrapper.bit]
  have part : Split (u.base (R:=16) (K:=108)).heap h f := (heap.symm ▸ sp : Split u.heap h f)
  obtain ⟨t,go,eq,res⟩ := Compare.viewRuns live ov.toMask part m.cert m.pad wld.ok mem mb (inAll mv)
    (useRay mid rev) (direction mid d) (d:=side) me ptr arg
  have run := (Compare.routine d (useRay mid rev) (direction mid d)).bank_runs
    (u.extra (R:=16) (K:=108)) go
  rw [Store.extend_base] at run
  let y := t.extend (u.extra (R:=16) (K:=108))
  have same (i : Fin 108) : y.reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
    simp [y,Store.extend,Store.extra]
  have fields : keep y = keep u := by
    exact congrArg₂ Prod.mk (same 5) (congrArg₂ Prod.mk (same 6) (congrArg₂ Prod.mk
      (same 7) (congrArg₂ Prod.mk (same 8) (same 15))))
  have out : y.reg 14 = t.reg 14 := by
    change (y.base (R:=16) (K:=108)).reg 14 = _
    rw [show y.base (R:=16) (K:=108) = t from Store.base_extend ..]
  refine ⟨u,y,pre,branch,run,eq.trans heap,⟨(same 0).trans now.site,(same 1).trans now.addr,
    (same 3).trans now.nil,fields.trans now.fields⟩,?_⟩
  rw [out,res,←val]
  cases mid <;> simp

end Seek

end DCH.Unified.Merger.SpineCore
