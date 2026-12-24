module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Release
import Mathlib.Tactic

/-! Follow the two cached locator links to recover all four contact caches and both search nodes. -/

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

def edgeSlot (east : Bool) : Fin 10 := if east then 3 else 2

def fetch (east : Bool) : Step R_tp 10 := .seqList [
  .read (port 0) (edgeSlot east) (port 4),
  .read (port 4) 2 (port 5),.read (port 4) 4 (port 6),
  .read (port 5) (if east then 1 else 0) (port 7),
  .read (port 7) 6 (port 8),
  .read (port 8) (if east then 3 else 1) (port 9),
  .read (port 6) (if east then 1 else 3) (port 10),
  .read (port 9) 5 (port (if east then 20 else 21)),
  .read (port 10) 5 (port (if east then 21 else 20)),
  .read (port 8) 2 (port (if east then 17 else 16)),
  .read (port 9) 2 (port (if east then 16 else 17)),
  .read (port 6) 2 (port (if east then 18 else 19)),
  .read (port 10) 2 (port (if east then 19 else 18))]

def staged (s : State) (east : Bool) (z : BoundRec) (l : Line) (q : Exact.Query) :=
  let a := source east q
  let c := far east q
  let t := ((((s.put (port 4) (.ptr z.addr)).put (port 5) (.ptr l.addr)).put
    (port 6) (.ptr c.addr)).put (port 7) (.ptr a.cache)).put (port 8) (.ptr a.addr)
  let u := (t.put (port 9) (.ptr (if east then q.a else q.b).addr)).put
    (port 10) (.ptr (if east then q.d else q.c).addr)
  let v := (u.put (port (if east then 20 else 21)) (.ptr (if east then q.a else q.b).node)).put
    (port (if east then 21 else 20)) (.ptr (if east then q.d else q.c).node)
  (((v.put (port (if east then 17 else 16)) (.ptr a.cache)).put
    (port (if east then 16 else 17)) (.ptr (if east then q.a else q.b).cache)).put
    (port (if east then 18 else 19)) (.ptr c.cache)).put
    (port (if east then 19 else 18)) (.ptr (if east then q.d else q.c).cache)

def Ports (s : State) (east : Bool) (q : Exact.Query) :=
  Contact.portData s q ∧ s.reg (port 20) = .ptr (firstNode east q).node ∧
    s.reg (port 21) = .ptr (lastNode east q).node

theorem fetch_runs {i : ℕ} {r : TieBookWrapper.Row}
    (cur : s.reg (port 0) = .ptr i) (row : s.heap.lookup i = some r)
    (at_ : r (edgeSlot east) = .ptr z.addr) (a : Read s.heap east z q)
    (first : Contact.Node s.heap (if east then q.a else q.b))
    (second : Contact.Node s.heap (if east then q.d else q.c)) :
    ∃ v, ((fetch east).toRoutine (port 27)).Runs s v 30 s.size ∧ v.heap = s.heap ∧
      saved v = saved s ∧ v.reg (port 0) = s.reg (port 0) ∧ Ports v (!east) q := by
  obtain ⟨rd,vert,⟨l,ml,lr,src⟩,⟨⟨_,ca,back⟩,_⟩,
    ⟨⟨_,aa,an,ac⟩,_,bb,bp,bc⟩,⟨⟨_,cc,cn,ck⟩,_,dd,dp,dc⟩⟩ := a
  obtain ⟨_,_,ra,nd⟩ := first
  obtain ⟨_,_,rf,fn⟩ := second
  change z.line = some l at ml
  have sl : boundRow z .nil 2 = .ptr l.addr := by
    change optPtr (z.line.map Line.addr) = _
    rw [ml];rfl
  have sf : boundRow z .nil 4 = .ptr (far east q).addr := by rw [←vert];rfl
  have sc : lineRow l (if east then 1 else 0) = .ptr (source east q).cache := by
    rw [←src];cases east <;> rfl
  have ex : (fetch east).exec s = some (staged s east z l q) := by
    cases east
    · change s.heap.lookup q.b.addr = _ at ra
      change s.heap.lookup q.c.addr = _ at rf
      cases Option.some.inj (bb.symm.trans ra)
      cases Option.some.inj (cc.symm.trans rf)
      simp [source,far] at ca back sf sc nd fn
      simp +decide [fetch,Step.exec,Step.seqList,Store.put,staged,cur,row,at_,rd,sl,sf,lr,sc,
        ca,back,aa,bb,cc,dd,nd,fn,an,ac,bc,ck,dp,dc,source,far]
    change s.heap.lookup q.a.addr = _ at ra
    change s.heap.lookup q.d.addr = _ at rf
    cases Option.some.inj (aa.symm.trans ra)
    cases Option.some.inj (dd.symm.trans rf)
    simp [source,far] at ca back sf sc nd fn
    simp +decide [fetch,Step.exec,Step.seqList,Store.put,staged,cur,row,at_,rd,sl,sf,lr,sc,
      ca,back,aa,bb,cc,dd,nd,fn,ac,bp,bc,cn,ck,dc,source,far]
  refine ⟨_,(Step.sound _ _ ex).1.mono (by cases east <;> decide) le_rfl,rfl,?_,?_,?_⟩
  · funext k;cases east <;> simp [reg_saved,staged,Store.put,apart]
  · cases east <;> simp +decide [staged,Store.put]
  cases east <;> simp +decide [Ports,Contact.portData,staged,Store.put,source,far,firstNode,lastNode]


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
