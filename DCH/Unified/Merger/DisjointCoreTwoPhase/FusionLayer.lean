module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionStore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open Splitter (Packet values firstPtr)
open DCH.Unified.JoinDelete
open Candidate
namespace Fusion

def Job.row (j : Job) (y : SiteData) (w : Word) :=
  siteRow y .nil .nil j.startL j.startR w

def layer (f : Heap) (j : Job) (x y : SiteData) (a b : Word) :=
  ((y.storage ∪ (x.storage ∪ f)).insert y.addr (j.row y b)).insert x.addr (siteRow x .nil a)

structure Result (side : Bool) (j : Job) (x y : SiteData) (f : Heap) : Prop where
  join : fastSplitter.closed x.handle _ (SplitterIO.joined j.left.items (values j.mid)
    j.right.items) x.splitterPhi x.storage
  forward : x = j.forward side x.addr x.handle x.splitterPhi x.storage
  contents : x.entries = j.items
  candidate : y.lo = j.revLo ∧ y.hi = j.revHi ∧ y.inner = j.vs ∧ y.closed ∧ y.polarity = !side
  shape : y = Candidate.header (!side) y.addr j.revLo j.revHi j.vs y.handle y.splitterPhi y.storage
  tree : fastSplitter.closed y.handle y.entries (SplitterIO.allBoth _) y.splitterPhi y.storage
  left : x.storage.Disjoint f
  right : y.storage.Disjoint (x.storage ∪ f)
  fresh : y.addr ∉ y.storage ∪ (x.storage ∪ f)
  new : ∀ row, x.addr ∉ (y.storage ∪ (x.storage ∪ f)).insert y.addr row

variable {side : Bool} {x y : SiteData} {j : Job} {a b : Word} {f g : Heap}

theorem layer_split (d : f.Disjoint g)
    (l : x.storage.Disjoint (f ∪ g))
    (r : y.storage.Disjoint (x.storage ∪ (f ∪ g)))
    (fresh : y.addr ∉ y.storage ∪ (x.storage ∪ (f ∪ g)))
    (new : x.addr ∉ (y.storage ∪ (x.storage ∪ (f ∪ g))).insert y.addr (j.row y b)) :
    Split (layer (f ∪ g) j x y a b) (layer f j x y a b) g ∧
    x.storage.Disjoint f ∧ y.storage.Disjoint (x.storage ∪ f) ∧
    y.addr ∉ y.storage ∪ (x.storage ∪ f) ∧
    x.addr ∉ (y.storage ∪ (x.storage ∪ f)).insert y.addr (j.row y b) := by
  rw [← Finmap.union_assoc] at r
  have sp : Split (y.storage ∪ (x.storage ∪ (f ∪ g))) (y.storage ∪ (x.storage ∪ f)) g :=
    ⟨by simp only [Finmap.union_assoc],rows_disjoint_union_left.mpr
      ⟨(rows_disjoint_union_right.mp r).2,rows_disjoint_union_left.mpr
        ⟨(rows_disjoint_union_right.mp l).2,d⟩⟩⟩
  have p := sp.insert (sp.fresh fresh).2 (j.row y b)
  exact ⟨p.insert (p.fresh new).2 _,(rows_disjoint_union_right.mp l).1,
    (rows_disjoint_union_right.mp r).1,(sp.fresh fresh).1,(p.fresh new).1⟩

theorem Result.contains (out : Result side j x y f) : Seed.Contains f (layer f j x y a b) :=
  fun _ _ lk => Divide.include_insert (out.new _) _ _ _ (Divide.include_insert out.fresh _ _ _
    (TieBookWrapper.rightRead out.right (TieBookWrapper.rightRead out.left lk)))

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
