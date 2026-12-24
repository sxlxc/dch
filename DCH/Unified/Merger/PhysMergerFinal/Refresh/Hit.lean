module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Installed
import Mathlib.Tactic

/-! On a crossing, trim the splitter and install the new boundary. The number of removed rows is paid for by the reserve of the old splitter. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)


def onHit (back : Bool) : Machine :=
  .seq (port 27) (Trim.dispatch (!back)) (program back)

structure Repaired (a : Enclosed w t) (z y : SiteData) (back : Bool) (s : State)
    (n k : ℕ) : Prop where
  addr : y.addr = z.addr
  cur : bankRegs s 0 = .ptr z.addr
  payload : StampedPayload w.x (!b) s.heap y (.ptr a.left.addr) (.ptr a.right.addr)
  frame : Contains w.ext s.heap
  installed : Installed w z y back s n
  queue : ∃ xs ys, w.sites = xs ++ z::ys ∧ Worklist s.heap (xs ++ y::ys) ∧
    ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
    k + coreOracleCost * (z.inner.length - y.inner.length) + archiveReserve (xs ++ y::ys) ≤
      archiveReserve w.sites + 35

theorem nd_site {xs ys : List SiteData}
    (nd : ((xs ++ z::ys).flatMap SiteData.ids).Nodup) : z.ids.Nodup := by
  rw [List.flatMap_append,List.flatMap_cons] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

theorem hit_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hp : s.heap = t.heap) (head : bankRegs s 0 = .ptr z.addr)
    (hit : bankRegs s 6 ≠ .nil)
    (open_ : bankRegs s 7 ≠ .ptr (Trim.bound z (!back)).vertex.cache → z.closed = false) :
    ∃ v k y, (onHit back).Runs s v k s.size ∧ Repaired a z y back v n k := by
  obtain ⟨xs,ys,queue,u,k,y,first,_,_,cur,change,pay,work,nd,inc,done,bill⟩ :=
    scan.dispatch_runs a mem hp head hit open_
  obtain ⟨q,l,load,link⟩ := fixed mem done
  obtain ⟨addr,lo,hi⟩ := stable change
  have live : Live y back l := ⟨nd_site nd,by
    rw [DisjointCoreFront.boundary,lo,hi];exact link⟩
  have ptr : bankRegs u 0 = .ptr y.addr := by rw [addr];exact cur
  obtain ⟨v,second,bank,out⟩ := program_runs (live.rows work pay) ptr load.1 (load.cache inc)
  have finish := installed done load bank lo hi l
  let d := update y back l q
  have fixedAddr : d.addr = z.addr := by cases back <;> exact addr
  have fixedReserve : siteReserve d = siteReserve y := by cases back <;> rfl
  have length : d.inner.length = y.inner.length := by cases back <;> rfl
  have same : bankRegs v 0 = bankRegs u 0 := congrFun bank (laneReg 0)
  refine ⟨v,k+1+27,d,(Routine.seq_runs (port 27) first second).mono le_rfl
    (max_le le_rfl first.output_size),fixedAddr,same.trans cur,?_,?_,finish,
    xs,ys,queue,?_,?_,?_⟩
  · rw [out]; exact live.payload pay q
  · rw [out]; exact outside a mem q l link inc lo hi
  · rw [out]; exact live.queue work nd q
  · rw [List.flatMap_append,List.flatMap_cons,show d.ids = y.ids from live.ids q]
    rwa [List.flatMap_append,List.flatMap_cons] at nd
  have sameReserve : archiveReserve (xs ++ d::ys) = archiveReserve (xs ++ y::ys) := by
    simp only [archiveReserve,List.map_append,List.map_cons,fixedReserve]
  rw [sameReserve,length]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
