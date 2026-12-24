module
public import DCH.Unified.Merger.TwoPhaseEngine.CellDispatch
public import DCH.Unified.Merger.TwoPhaseEngine.SplitShoot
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

open FingerTree24Mut (Step)
variable {j : Job S T H} {l r : ColumnRay.Shot} {i : ℕ} {c : PointCertificate S T H}

/-- A LIFO result feed needs the eastern subtree first. Reverse just
the two child links, leaving the successor of the original split last. -/
def exchange : Step R_tp 10 := .seqList [
  .read (port 0) 9 (port 1), .read (port 1) 9 (port 2),
  .write (port 1) 9 (port 0), .write (port 0) 9 (port 2), .copy (port 1) (port 0)]

def swapTop := exchange.toRoutine (port 27)

theorem Fork.exchange_runs (fork : Fork s t j w g n i l r) (same : u.reg = t.reg)
    (out : Landed x sd τ c t.heap l r u.heap) :
    ∃ y, swapTop.Runs u y 9 u.size ∧ y.reg (port 0) = .ptr r.site.addr ∧
      saved y = saved u ∧ field y.heap r.site.addr 9 = .ptr l.site.addr ∧
      field y.heap l.site.addr 9 = r.work := by
  obtain ⟨_,_,_,br,_⟩ := fork
  have ptr : u.reg (port 0) = .ptr l.site.addr := by rw [same];exact br.head
  have link : l.work = .ptr r.site.addr := by
    have h := br.link
    rw [field,br.left.site] at h
    exact h
  have ne : l.site.addr ≠ r.site.addr :=
    fun eq => br.separate (a:=l.site.addr) (by simp [Shot.cells]) (by rw [eq];simp [Shot.cells])
  obtain ⟨_,_,⟨a,b,d,e,f,rd,_⟩,⟨p,q,v,h,m,lk,_⟩⟩ := out
  let L := siteRow (Scan.finished l.site true l.line a b d) l.p l.q e f l.work
  let R := siteRow (Scan.finished r.site false r.line p q v) r.p r.q h m r.work
  change u.heap.lookup l.site.addr = some L at rd
  change u.heap.lookup r.site.addr = some R at lk
  have left : L 9 = .ptr r.site.addr := link
  have right : R 9 = r.work := rfl
  let H := (u.heap.insert r.site.addr (Function.update R 9 (.ptr l.site.addr))).insert
    l.site.addr (Function.update L 9 r.work)
  let b := ((u.put (port 1) (.ptr r.site.addr)).put (port 2) r.work).put (port 0) (.ptr r.site.addr)
  let y : State := ⟨b.reg,H⟩
  have ev : exchange.exec u = some y := by
    simp (disch := apply Fusion.ports;decide) [exchange,Step.exec,Step.seqList,Store.put,
      ptr,rd,lk,left,right,Finmap.lookup_insert_of_ne _ ne,y,H,b]
  refine ⟨y,(Step.sound _ _ ev).1,by simp [y,b,Store.put],?_,?_,?_⟩
  · funext i
    change b.reg (slot i) = u.reg (slot i)
    simp [b,Store.put,apart]
  · change field H _ _ = _
    simp [field,H,Finmap.lookup_insert_of_ne _ ne.symm]
  change field H _ _ = _
  simp [field,H]

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
