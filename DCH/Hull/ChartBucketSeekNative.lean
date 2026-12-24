module

public import DCH.Hull.ChartBucketSeekSymbols
import Mathlib.Tactic

/-! Connect the returned frame to both branches of the native parent
repair. A proof of the complete child table produces the local inputs
of the resident overflow worker. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open NavigationChildren (Cell)
open NavigationSpliceRepack (externalHeap)
open NavigationPublishSplit (available)
open NavigationOverflow (sequence)
open PairPage (Named)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u s : Split.Log.Mem} {fs : List Record}

def kept (c : Config) (z : Parent) (a : Layout) (r : Splice) (h : Rows 6) :=
  available (externalHeap h r.children) (c.page z.1) a.descriptor a.header a.ordinary a.history
def flags (a : Layout) (r : Splice) (epoch : Epoch) := slots a.slot (epoch.tree.fresh+1) r.loc
def entries (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (o : Ordering) :=
  sequence (focusAt c z x) (lo c epoch x z o) (hi c epoch x z o)

theorem kept_eq (p : Prepared c post epoch fb x z o a r u) :
    Arena.project (F:=4) (a.kept (c.page z.1) u.heap)=kept c z a r u.heap := by
  unfold Layout.kept kept
  rw [p.children,NavigationSpliceRepack.projectedCore]
  rfl

theorem refs (p : Prepared c post epoch fb x z o a r u) :
    PageEditMachine.Ref (Locate.addr post 0) (kept c z a r u.heap) (.tip (lo c epoch x z o)) r.one ∧
    PageEditMachine.Ref (Locate.addr post 0) (kept c z a r u.heap) (.tip (hi c epoch x z o)) r.two ∧
    List.Forall₂ (fun d e => PageEditMachine.Ref (Locate.addr post 0) (kept c z a r u.heap) (.tip e) d)
      r.descriptors (entries c epoch x z o) ∧
    ∀e∈entries c epoch x z o,NavigationBuildMachine.Bounds (Locate.addr post 0)
      (flags a r epoch) fb post.tag (kept c z a r u.heap) e := by
  rw [←kept_eq p]
  exact ⟨p.low.1,p.high.1,wire_parts p.wired⟩

/-- Only the measured page registers are read by the splice worker.
The return stack itself can be suspended in a separate heap frame. -/
structure Registers (c : Config) (u : Split.Log.Mem) (z : Parent) : Prop where
  page : u.reg 45=.ptr (c.page z.1)
  arity : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ)
  degree : u.reg 26=.scalar ((Kinetic.degree c.exponent:ℕ):ℝ)
  right : 2*Kinetic.degree c.exponent≤z.2.arity → u.reg 48=.scalar ((z.2.arity+1-Kinetic.degree c.exponent:ℕ):ℝ)
  full : check.target u=some (decide (2*Kinetic.degree c.exponent≤z.2.arity))

theorem registers (top : Popped (Locate.addr c) s u (degree c.exponent) (call c x z) fs) :
    Registers c u z := ⟨top.page,top.arity,top.degree,top.right,top.full⟩

theorem native_local (p : Prepared c post epoch fb x z o a r u)
    (top : Registers c u z)
    (full : 2*degree c.exponent≤z.2.arity) (positive : 0<degree c.exponent) :
    ∃image n,Split.Log.Input (Locate.addr post 0) (flags a r epoch) u (c.page z.1) a.descriptor a.header
      (store c z) (focusAt c z x) (degree c.exponent) (lo c epoch x z o) (hi c epoch x z o)
      r.one r.two r.pre r.current r.rest a.ordinary a.history image n fb post.tag := by
  obtain ⟨image,n,res⟩ := p.resident
  obtain ⟨l,h,all_,bounds⟩ := refs p
  have spine := p.spine
  have head := p.head
  rw [p.children] at res spine head
  exact ⟨image,n,res,spine,p.prior,head,top.page,p.cursor,p.first,p.second,top.degree,top.right full,
    positive,full,p.length,l,h,all_,bounds⟩

abbrev Side := Sentinels.Symbolic.Store PairPage.Child
abbrev NamedSide := Sentinels.Symbolic.RecordKeys.Store Named
def namedSide (c : Config) (l : Side) : NamedSide :=
  Sentinels.Symbolic.RecordKeys.Store.named c.tag (treeNamed c.tag 0) l

theorem pair (epoch : Epoch) (x : Leaf) (o : Ordering) (full : 2*degree c.exponent≤z.2.arity) :
    ∃l h,fixed c epoch x z o=.two l h := by
  simp only [fixed,Sentinels.Symbolic.Store.repair,ite_eq_right (Nat.not_lt.mpr full)]
  exact ⟨_,_,rfl⟩

theorem ends (parent : ℕ) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    {l h} (split_ : fixed c epoch x z o=.two l h) :
    Split.Log.Ends post.tag (event epoch z parent l h) (changed c epoch x z o) := by
  rw [tag,named cached,split_]
  intro a b eq
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
  simp [Sentinels.Symbolic.RecordKeys.Store.named,event]

theorem native (p : Prepared c post epoch fb x z o a r u)
    (top : Popped (Locate.addr c) s u (degree c.exponent) (call c x z) fs)
    (full : 2*degree c.exponent≤z.2.arity) (positive : 0<degree c.exponent) :
    ∃image n,Split.Log.Input (Locate.addr post 0) (flags a r epoch) u (c.page z.1) a.descriptor a.header
      (store c z) (focusAt c z x) (degree c.exponent) (lo c epoch x z o) (hi c epoch x z o)
      r.one r.two r.pre r.current r.rest a.ordinary a.history image n fb post.tag :=
  native_local p (registers top) full positive

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
