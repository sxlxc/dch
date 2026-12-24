module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Harvest
public import DCH.Unified.Merger.PhysMergerFinal.Classified
import Mathlib.Tactic

/-! A constant-time test for a neighboring owner defined by the deleted
pivot. The test compares the snapshot's three scalar fields, without
dereferencing the old pivot address or its retired cache. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

open FingerTree24Mut (Step)
open TieBookWrapper (Row)
namespace Tip

abbrev Scratch := Store 8 10
variable {m : Scratch} {q v : TaggedPoint} {i j : ℕ} {c : Cut}
def initial (i : ℕ) (v : TaggedPoint) : Fin 8 → Word :=
  ![.ptr i,.scalar v.pt.1,.scalar v.pt.2,.scalar v.tag.code,.nil,.nil,.nil,.nil]

def test (east : Bool) : Step 8 10 :=
  .seqList [.read 0 7 5, .ifEq 5 4 .skip
    (.seqList [.read 5 (if east then 0 else 1) 6, .read 6 0 7, .ifEq 7 1
      (.seqList [.read 6 1 7, .ifEq 7 2
        (.seqList [.read 6 2 7, .ifEq 7 3 .skip (.clear 5)]) (.clear 5)]) (.clear 5)])]

def detector (east : Bool) := (test east).toRoutine 4
def fee := (test true).cost

theorem fee_eq (east : Bool) : (test east).cost = fee := by cases east <;> rfl

def Matches (w : Work root I J K G u b flip p xs h f s out) (east : Bool) (ans : Word) :=
  (ans = .nil ∨ ∃ i, ans = .ptr i) ∧
  ∀ i, ans = .ptr i ↔ ∃ c ∈ suspect w east, AtTip w east c ∧ c.addr = i


private theorem linked {r row : Row} {g : Heap} {k : ℕ}
    (lk : g.lookup i = some r) (owner : r 7 = .ptr j)
    (hit : g.lookup j = some row) (field : row (if east then 0 else 1) = .ptr k)
    (cache : g.lookup k = some (cutPointRow q)) :
    ∃ t : Scratch, (test east).exec ⟨initial i v,g⟩ = some t ∧ t.heap = g ∧
      t.reg 5 = if q = v then .ptr j else .nil := by
  have eq : q = v ↔ q.pt.1 = v.pt.1 ∧ q.pt.2 = v.pt.2 ∧ q.tag.code = v.tag.code := by
    constructor
    · rintro rfl;exact ⟨rfl,rfl,rfl⟩
    rintro ⟨a,b,c⟩
    exact congrArg₂ TaggedPoint.mk (Prod.ext a b) (Tag.code_injective c)
  simp +decide [test,Step.seqList,Step.exec,Store.put,initial,lk,owner,hit,field,cache,cutPointRow,eq]
  split_ifs <;> simp_all

private theorem unlinked {r : Row} {g : Heap}
    (lk : g.lookup i = some r) (owner : r 7 = .nil) :
    ∃ t : Scratch, (test east).exec ⟨initial i v,g⟩ = some t ∧ t.heap = g ∧ t.reg 5 = .nil := by
  simp +decide [test,Step.seqList,Step.exec,Store.put,initial,lk,owner]

def guard (w : Work root I J K G u b flip p xs h f s out) (east : Bool) : Loc :=
  if east then w.hi else w.lo

private theorem pinned {g : Heap} (sub : CertRefine.Seed.Contains w.ext g)
    (east : Bool) :
    ∃ r, g.lookup (guard w east).addr = some (r : Row) ∧
      r 7 = DCH.Unified.JoinDelete.optPtr ((suspect w east).map Cut.addr) ∧
      ∀ c ∈ suspect w east, ∃ row k, g.lookup c.addr = some (row : Row) ∧
        row (if east then 0 else 1) = .ptr k ∧
        g.lookup k = some (cutPointRow (if east then c.left.point else c.right.point)) := by
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  obtain ⟨_,_,a,b'⟩ := w.post.model.span
  have old : guard w east ∈ w.x.lane b := by cases east <;> simp [guard,a]
  have new_ : guard w east ∈ w.data.lane b := by cases east <;> simp [guard,b']
  have addr : (suspect w east).map Cut.addr = (guard w east).shortcut :=
    linked_addr live.graph (inAll old)
  have pins := front_pinned w.post sub b
  obtain ⟨_,⟨_,lk,_,tag⟩,_⟩ := (w.post.live _ _ new_).2
  obtain ⟨_,_,post⟩ := w.post.slab
  have owner := tag.resolve_right fun a =>
    post.decoded _ (by cases east <;> simp [guard]) a.2.2.2
  refine ⟨_,sub _ _ lk,by rw [addr,owner],?_⟩
  intro c mc
  have sh : (guard w east).shortcut = some c.addr := by
    rw [←addr,show suspect w east = some c from mc]
    rfl
  obtain ⟨q,mq,eq⟩ := pins.owner _ new_ _ sh
  obtain ⟨z,mz,ad,l,r⟩ := w.post.model.cuts _ _ mq
  obtain rfl := cut_addr_inj live.graph (suspect_mem mc) (CutList.retained_mem.mp mz).1
    (eq.symm.trans ad)
  obtain ⟨⟨lc,rc⟩,_,_,_,_,_,hit,west,east',_⟩ := pins.pins _ _ mq
  rw [eq,l,r] at *
  cases east
  · exact ⟨_,_,hit,east',rc⟩
  exact ⟨_,_,hit,west,lc⟩

theorem detector_runs {g : Heap} (sub : CertRefine.Seed.Contains w.ext g) (east : Bool) :
    ∃ t : Scratch, (detector east).Runs ⟨initial (guard w east).addr w.a.pivot.point,g⟩ t
      fee g.keys.card ∧ t.heap = g ∧ Matches w east (t.reg 5) := by
  obtain ⟨r,lk,owner,pin⟩ := pinned sub east
  rw [←fee_eq east]
  cases e : suspect w east with
  | none =>
    rw [e] at owner
    obtain ⟨t,run,hp,ans⟩ := unlinked (v:=w.a.pivot.point) (east:=east) lk owner
    refine ⟨t,?_,hp,Or.inl ans,?_⟩
    · have go := (Step.sound _ 4 run).1
      cases east <;> exact go
    simp [ans,e]
  | some c =>
    rw [e] at owner
    obtain ⟨row,k,hit,field,cache⟩ := pin c e
    obtain ⟨t,run,hp,ans⟩ := linked (v:=w.a.pivot.point) lk owner hit field cache
    refine ⟨t,?_,hp,?_⟩
    · have go := (Step.sound _ 4 run).1
      cases east <;> exact go
    rw [ans]
    by_cases tip : (if east then c.left.point else c.right.point) = w.a.pivot.point <;>
      simp [Matches,AtTip,tip,e]

end Tip
end DCH.Unified.Merger.PhysMergerFinal.Finish
