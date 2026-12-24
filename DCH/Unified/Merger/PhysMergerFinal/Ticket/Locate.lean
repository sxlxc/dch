module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Outer
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Write
import Mathlib.Tactic

/-! Fetch all four search cache pointers from the two surviving source nodes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open Refine (main packed Code Scratch)
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {words : Words} {init : Scratch} {marks : List (Mark w τ)}

def edgeLocate (east : Bool) : Step R_tp 10 := .seqList [
  .read (port 20) 7 (port (if east then 6 else 4)),
  .read (port 21) 7 (port (if east then 5 else 7)),
  .read (port (if east then 6 else 4)) 1 (port (if east then 7 else 5)),
  .read (port (if east then 5 else 7)) 3 (port (if east then 4 else 6)),
  .read (port 4) 2 (port 16), .read (port 5) 2 (port 17),
  .read (port 6) 2 (port 18), .read (port 7) 2 (port 19)]

def located (s : State) (east : Bool) (q : Exact.Query) :=
  let r := ((s.put (port (if east then 6 else 4)) (.ptr (firstNode east q).addr)).put
    (port (if east then 5 else 7)) (.ptr (lastNode east q).addr))
  let t := (r.put (port (if east then 7 else 5)) (.ptr (if east then q.d else q.b).addr)).put
    (port (if east then 4 else 6)) (.ptr (if east then q.a else q.c).addr)
  (((t.put (port 16) (.ptr q.a.cache)).put (port 17) (.ptr q.b.cache)).put
    (port 18) (.ptr q.c.cache)).put (port 19) (.ptr q.d.cache)

theorem edgeLocate_runs (inc : Contains w.ext s.heap) (orig : Origin w east o q)
    (ptr : s.reg (port 20) = .ptr o.leftSrc.node) (dst : s.reg (port 21) = .ptr o.rightSrc.node) :
    ∃ v, ((edgeLocate east).toRoutine (port 27)).Runs s v 20 s.size ∧ v.heap = s.heap ∧
      saved v = saved s ∧ Ports v east q := by
  rw [←orig.first] at ptr
  rw [←orig.last] at dst
  have fst : firstNode east q ∈ w.data.lane (if east then b else !b) := by
    cases east;exact orig.sta.mem.1;exact orig.cur.mem.1
  have snd : lastNode east q ∈ w.data.lane (if east then !b else b) := by
    cases east;exact orig.cur.mem.2;exact orig.sta.mem.2
  obtain ⟨_,read,ls⟩ := lane_node (w.post.tagged _) fst
  obtain ⟨_,read',rs⟩ := lane_node (w.post.tagged _) snd
  have lr := inc _ _ read
  have rr := inc _ _ read'
  obtain ⟨_,_,sta⟩ := orig.sta
  obtain ⟨_,_,cur⟩ := orig.cur
  obtain ⟨⟨_,aa,an,ac⟩,_,bb,bp,bc⟩ := (pair sta).mono inc
  obtain ⟨⟨_,cc,cn,ck⟩,_,dd,dp,dc⟩ := (pair cur).mono inc
  have ex : (edgeLocate east).exec s = some (located s east q) := by
    cases east <;> simp [firstNode,lastNode] at ptr dst lr rr ls rs <;> simp +decide [edgeLocate,Step.exec,Step.seqList,Store.put,located,ptr,dst,lr,rr,
      ls,rs,aa,bb,cc,dd,an,bp,cn,dp,ac,bc,ck,dc,firstNode,lastNode]
  refine ⟨_,(Step.sound _ _ ex).1.mono (by cases east <;> decide) le_rfl,rfl,?_,?_⟩
  · funext k;cases east <;> simp [reg_saved,located,Store.put,apart]
  cases east <;> simp +decide [Ports,Contact.portData,located,Store.put,ptr,dst]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
