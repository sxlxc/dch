module
public import DCH.Unified.Merger.TwoPhaseEngine.BranchChildren
public import DCH.Unified.Merger.TwoPhaseEngine.WalkGeneral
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
open FingerTree24Mut (Step)

variable {s u t : State} {l r : ColumnRay.Shot} {v : Loc}
  {z : SiteData} {g : Heap} {i : ℕ}

/-- Read both child headers, the pivot cache, and the west cursor directly
from the divided worklist. This runs in the ray bank. -/
def launchSplit : Step R_tp 10 := .seqList [
  .copy (port 0) (high 10), .read (port 0) 9 (high 11),
  .read (port 0) 3 (port 1), .read (port 1) 1 (high 6),
  .copy (high 6) (high 7), .copy (high 6) (high 8), .copy (high 6) (high 9),
  .read (port 0) 7 (port 2), .read (port 2) 2 (high 12), .clear (high 15)]

theorem Branch.launch (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (atWest : l.l = .ptr v.addr) (west : ∃ row, t.heap.lookup v.addr = some row ∧
      row 2 = .ptr v.cache) :
    ∃ y, (launchSplit.toRoutine (port 27)).Runs s y 19 s.size ∧ y.heap = t.heap ∧
      Wing.At y (l.bound true).vertex v ∧
      bankRegs y 10 = .ptr l.site.addr ∧ bankRegs y 11 = .ptr r.site.addr := by
  obtain ⟨row,rd,cache⟩ := west
  have hdr := br.left.site
  have bound := br.left.bound
  have link : l.work = .ptr r.site.addr := by
    have h := br.link
    rw [field,hdr] at h
    exact h
  have h3 : l.header l.l l.r 3 = .ptr (l.bound true).addr := rfl
  have h7 : l.header l.l l.r 7 = .ptr v.addr := atWest
  have h9 : l.header l.l l.r 9 = .ptr r.site.addr := link
  let w := Word.ptr (l.bound true).vertex.cache
  have h1 : boundRow (l.bound true) l.stop 1 = w := rfl
  let a := ((s.put (high 10) (.ptr l.site.addr)).put (high 11) (.ptr r.site.addr)).put
    (port 1) (.ptr (l.bound true).addr)
  let b := (((a.put (high 6) w).put (high 7) w).put (high 8) w).put (high 9) w
  let y := ((b.put (port 2) (.ptr v.addr)).put (high 12) (.ptr v.cache)).put (high 15) .nil
  have ne (i j : Fin 32) : high i ≠ port j := apart _ _
  have ev : launchSplit.exec s = some y := by
    simp (disch := first | exact ne _ _ | exact (ne _ _).symm |
      apply Exact.high_ne;decide | apply Fusion.ports;decide)
      [launchSplit,Step.seqList,Step.exec,Store.put,head,hp,hdr,bound,h3,h7,h9,h1,rd,cache,y,b,a]
  refine ⟨y,(Step.sound _ _ ev).1,hp,?_⟩
  change (y.reg (high 12) = _ ∧ y.reg (high 15) = _ ∧ y.reg (high 6) = w ∧
    y.reg (high 7) = w ∧ y.reg (high 8) = w ∧ y.reg (high 9) = w) ∧
    y.reg (high 10) = _ ∧ y.reg (high 11) = _
  simp (disch := first | exact ne _ _ | apply Exact.high_ne;decide) [y,b,a,Store.put]

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
