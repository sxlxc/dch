module

public import DCH.Hull.ChartEpochOrder
import Mathlib.Tactic

/-! Split a tagged update immediately before the symbolic journal is
executed. The split keeps the actual tickets chosen on insertion, the
actual locator on deletion, and the exact command order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine Parametric Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {hp : VerticalHeap H D}
  {j : ℕ}

structure Plan where
  dictionary : ℕ
  primary : ℕ
  owner : ℕ
  journal : TimeM ℕ (List SCall)

def Plan.front (z : Plan) := z.dictionary+z.primary+z.owner+z.journal.time

def emitAdd (a : Tagged hs hp j) (p : Point) (big : 256≤j)
    (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live) : Plan :=
  let book := a.book.intern p
  let s := a.data.rebase (a.book.intern_ok p).1
  let z := s.frame.add p big room fresh
  ⟨book.time,(s.frame.store.add hs (degree j) (rankBudget j) p).time,
    (LineMap.write s.owners p z.data.primary.address).time,z.data.emit book.ret.tag⟩

def emitErase (a : Tagged hs hp j) (p : Point) (big : 256≤j)
    (member : p∈a.data.live) : Plan :=
  let s := a.data
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
  let i := k.ret.1.1
  let z := s.frame.erase i k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  ⟨0,(s.frame.store.remove hs (rankBudget j) s.frame.epoch.valid.2.2 i).time,
    k.time,z.data.emit a.book.tag⟩

def publish (a b : Tagged hs hp j) (z : Plan) :=
  ExecSymbolic hp b.book.decode b.book.tag j a.data.idx z.journal.ret

structure Executes (a : Tagged hs hp j) (v : TimeM ℕ (Tagged hs hp j))
    (z : Plan) (ps : List Point) : Prop where
  index : v.ret.data.idx=(publish a v.ret z).ret.data
  order : v.ret.data.scan.ret=ps
  price : z.front+(publish a v.ret z).time+1≤v.time

theorem add_exact (a : Tagged hs hp j) (p : Point) (big room fresh) :
    Executes a (a.add p big room fresh) (emitAdd a p big room fresh)
      (p::a.data.scan.ret) := by
  refine ⟨rfl,add_scan a p big room fresh,?_⟩
  let z := emitAdd a p big room fresh
  let t := (publish a (a.add p big room fresh).ret z).time
  change z.dictionary+z.primary+z.owner+z.journal.time+t+1≤
    z.dictionary+(z.primary+(z.journal.time+t+1)+z.owner+3)+2
  omega

theorem erase_exact (a : Tagged hs hp j) (p : Point) (big live) :
    Executes a (a.erase p big live) (emitErase a p big live)
      (a.data.scan.ret.erase p) := by
  refine ⟨rfl,erase_scan a p big live,?_⟩
  let z := emitErase a p big live
  let t := (publish a (a.erase p big live).ret z).time
  change 0+z.primary+z.owner+z.journal.time+t+1≤
    z.owner+(z.primary+(z.journal.time+t+1))+3+1
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
