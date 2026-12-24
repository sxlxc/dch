module

public import DCH.Parametric.RecordBudget
public import DCH.Parametric.RecordQuery
public import DCH.Parametric.TaggedKernel
import Mathlib.Tactic

/-! An online directory extension reuses the stored rows, bounded
historical endpoint records and current chunk worker cells verbatim. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {S : Set Point} {x y : Point→ℕ}

theorem Row.of_congr (ex : x p=y p) : Row.ofPoint x p=Row.ofPoint y p := by simp only [ofPoint,powers,ex]

theorem Key.support_eq {k : Leaf} (ok : Support.leaf S k) (valid : ∀ p∈S,x p=y p) :
    Key.named x k=Key.named y k := by
  cases k with
  | zero | bottom | top => rfl
  | crossing e => simp only [Key.named,Row.ofPoint,powers,valid e.left ok.1,valid e.right ok.2]

theorem Page.support_eq {α β : Type*} {P : α→Prop} {a b : α→β} {t : Symbolic.Page α}
    (ok : Support.page S P t) (valid : ∀ p∈S,x p=y p) (equal : ∀ d,P d→a d=b d) :
    Page.named x a t=Page.named y b t := by
  induction t with
  | tip e => obtain ⟨u,l,r⟩ := ok;simp only [Page.named,Item.named,equal _ u,Key.support_eq l valid,Key.support_eq r valid]
  | fork lo hi lh rl _ _ il ir =>
    obtain ⟨ll,hh,ab,ba,l,r⟩ := ok
    simp only [Page.named,Key.support_eq ll valid,Key.support_eq hh valid,Key.support_eq ab valid,Key.support_eq ba valid,il l,ir r]

theorem tree_support_eq {h : ℕ} {t : Symbolic.Tree h} (ok : Support.tree S h t) (valid : ∀ p∈S,x p=y p) :
    treeNamed x h t=treeNamed y h t := by
  induction h with
  | zero => exact congrArg (t.1,·) (Key.support_eq ok valid)
  | succ h ih => simp only [treeNamed,Store.named,Page.support_eq ok valid (fun _ hv => ih hv)]

theorem Mutable.support_eq {H : Type} {m : Symbolic.Mutable H} {K : Set ℕ} (ok : Support.mutable S K m)
    (valid : ∀ p∈S,x p=y p) : Mutable.named x m=Mutable.named y m := by
  have root : Root.named x m.tree.root=Root.named y m.tree.root := by
    have a := ok.1.1;cases q : m.tree.root with
    | empty => rfl
    | live h t => rw [q] at a;exact congrArg (Root.live h) (tree_support_eq a valid)
  have extents : (fun i => Site.named x (m.tree.extents i))=(fun i => Site.named y (m.tree.extents i)) := by
    funext i;obtain ⟨l,r⟩ := ok.1.2 i;simp only [Site.named,Key.support_eq l valid,Key.support_eq r valid]
  have limits : names x m.bounds=names y m.bounds := by
    funext i;obtain ⟨l,r⟩ := ok.2.2 i;simp only [names,Key.support_eq l valid,Key.support_eq r valid]
  simp only [Mutable.named,State.named,root,extents,limits]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys

namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {b : TicketBook}

theorem scope (s : TaggedPhase hs hp b j) :
    (↑s.live : Set Point)⊆b.domain ∧ Sentinels.Symbolic.Support.mutable b.domain {i | i<b.next} s.idx := by
  obtain ⟨n,ps,sc,cs,time,prim,eq,hist,bound⟩ := s.history
  refine ⟨fun q m => bound (hist.plain.live (eq ▸ m)),?_⟩
  exact (hist.reticket (tag':=b.tag) (next:=b.decode) b.domain {i | i<b.next} bound (fun p m => ⟨rfl,(b.named m).1⟩) (fun _ _ => rfl)).1

theorem rows_scoped (s : TaggedPhase hs hp b j) {c : Piece} (mem : c∈allPieces (s.frame.store.views s.frame.valid))
    {p : Point} (on : p∈c.points) : p∈b.domain := by
  obtain ⟨v,here,vc⟩ := List.mem_flatMap.mp mem
  have pc : p∈UpperChain v.lines := v.valid.1 ▸ (show p∈(sequence v.tree).flatMap Piece.points from List.mem_flatMap.mpr ⟨c,vc,on⟩)
  have pt := upperVertices_subset _ (mem_upperChain.mp pc)
  apply (scope s).1;change p∈s.frame.epoch.lines
  rw [←frame_covered s.frame];exact mem_covered.mpr ⟨v,here,pt⟩

structure Resident (s : TaggedPhase hs hp b j) where
  cells : Table
  index : Sentinels.Symbolic.RecordKeys.Mutable V
  store : HeapRows b.tag cells (allPieces (s.frame.store.views s.frame.valid)) s.frame.fresh
  projection : index=Sentinels.Symbolic.RecordKeys.Mutable.named b.tag s.idx

def Resident.init (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (b : TicketBook) (j : ℕ) :
    Resident (TaggedPhase.empty hs hp b j) :=
  ⟨empty,Sentinels.Symbolic.RecordKeys.empty hp,⟨Memory.empty _,fun _ m => (List.not_mem_nil m).elim⟩,rfl⟩

def Resident.rebase {s : TaggedPhase hs hp b j} (r : Resident s) (c : TicketBook) (e : b.Extends c) :
    Resident (s.rebase e) := by
  refine ⟨r.cells,r.index,⟨⟨?_,r.store.outside,r.store.unique⟩,r.store.small⟩,?_⟩
  · intro piece m
    rw [r.store.current piece m]
    unfold bundleOf
    exact congrArg bundle (List.map_congr_left (fun p on => Row.of_congr (e.tag p (rows_scoped s m on)).symm))
  · exact r.projection.trans (Sentinels.Symbolic.RecordKeys.Mutable.support_eq (scope s).2 (fun p m => (e.tag p m).symm))

end DCH.Parametric.Outer.Catalog.RecordCatalog
