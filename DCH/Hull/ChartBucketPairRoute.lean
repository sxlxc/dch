module

public import DCH.Hull.ChartBucketPairSeats
import Mathlib.Tactic

/-! Recover both public and update routing from the paired parent.
The selected ordinary child is one of the two resident leaves. The
historical children retain their own null continuation fields. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open NavigationBuildMachine (Bounds)
open HierarchySeekMachine (Held Handles)
open QueryPageMachine (selected directory)
open BucketMemory.Native (Joint)
open scoped Classical

def hidden (c : Config) (m : Fleet) := c.area m\c.pages
def layerSlots (x : Child) (l b lo : ℕ) : Handles
  | 0,t => slots x l b t
  | _+1,_ => lo

def layout (c : Config) (x y : Child) := pair (item c x) (item c y)
def paired (c : Config) (u : ℕ) (x y : Child) : Sentinels.Symbolic.RecordKeys.Tree 1 := (u,layout c x y)

structure RootData (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) (x y : Child) (l b u side lo hi : ℕ) : Prop where
  link : ∃row root,h.lookup (c.page u)=some row ∧ row 0=.ptr root ∧ row 4=.ptr (c.registry.nodes.address (.head u)) ∧
    BTree.Addressed.DirectoryMachine.Stored (fun v => Locate.addr c 0 v.data)
      (Arena.project h) (directory (layout c x y).dir) root
  nav : NavigationSidecar.At (Locate.addr c 0) (slots x l b) fb c.tag (Arena.project h) (layout c x y) side lo hi
  base : Held (Arena.project h) (m (c.page u)).header 3 (.ptr side)

variable {c : Config} {m : Fleet} {h : Rows 6} {fb : Row} {x y : Child} {l b u side lo hi : ℕ}
variable {epoch : Epoch} {db : DB}

theorem path (c : Config) (x y : Child) (z : ℝ) :
    (selected (↑z) (layout c x y).dir).ret.data=name c x ∨
    (selected (↑z) (layout c x y).dir).ret.data=name c y := by
  simp only [layout,pair,Page.link,selected,QueryPageMachine.directory,BTree.Addressed.DirectoryMachine.selectChild,
    BTree.Addressed.branch]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem kept_page {j row} (hj : j∈c.pages) (read : h.lookup j=some row) :
    (mask h (hidden c m)).lookup j=some row := by
  simp [mask_lookup,hidden,hj,read]

theorem root_nodes (x y : Child) (u : ℕ) :
    (Sentinels.Symbolic.Root.live 1 (Sentinels.Symbolic.pair u x y)).nodes=[u,x.1,y.1] := rfl

theorem root_name (c : Config) (x y : Child) (u : ℕ) :
    Root.named c.tag (.live 1 (Sentinels.Symbolic.pair u x y))=.live 1 (paired c u x y) := by
  rw [Root.named,←pair_named];rfl

theorem RootData.routing (data : RootData c m h fb x y l b u side lo hi)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) (bare : Bare c h m)
    (left : Seat c h fb x l) (right : Seat c h fb y b) (active : c.active u)
    (root : c.root=.ptr (c.page u)) (eq : epoch.tree.root=.live 1 (Sentinels.Symbolic.pair u x y)) :
    Routing c h m epoch := by
  obtain ⟨v,rt,rd,ptr,_,dir⟩ := data.link
  let q := mask h (hidden c m)
  have rep {z j} (seat : Seat c h fb z j) :
      VerticalPathMachine.Rep c.page (Arena.project q) 0 (name c z) := by
    obtain ⟨w,look,leaf,_⟩ := seat.page
    exact ⟨_,LeafPage.data (kept_page (joint.allocated _ seat.live) look),leaf⟩
  refine ⟨⟨Arena.project q,?_,NavigationSpliceRepack.projected (mask_keep h (hidden c m)),?_⟩,?_⟩
  · rw [eq,root_name]
    refine ⟨root,_,rt,LeafPage.data (kept_page (joint.allocated _ active) rd),ptr,?_,?_⟩
    · unfold q;rw [mask_project];exact (plain joint bare).query dir
    · intro z
      change VerticalPathMachine.Rep c.page (Arena.project q) 0 (selected _ (layout c x y).dir).ret.data
      rcases path c x y z with l|r
      · rw [l];exact rep left
      · rw [r];exact rep right
  · rw [Arena.project_keys,show q.keys=h.keys\hidden c m from mask_keys ..]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [hidden,Finset.mem_sdiff] at this
    tauto
  · rw [eq,root_nodes]
    simp [active,left.live,right.live]

theorem Seat.stored (seat : Seat c h fb x l) (p : Plain (Arena.project h) (hidden c m)) (slots : Handles)
    (arg : slots 0 (name c x)=l) :
    HierarchySeekMachine.Stored (Locate.addr c) slots fb c.tag (Arena.project (mask h (hidden c m)))
      0 (name c x) .nil := by
  have bound := seat.tip (Locate.addr c 0) (slots 0) rfl arg
  obtain ⟨_,_,_,_,_,_,_,key,_,valid,_⟩ := bound.get
  change PageKeyMachine.CutAt (Arena.project h) fb (slots 0 (name c x)) (.key (name c x).2) at key
  have held : Held (Arena.project h) (slots 0 (name c x)) 3 .nil := by rw [arg];exact seat.use.closed
  rw [mask_project]
  exact .leaf (p.opaque.hold key held) (p.opaque.cut key) valid

theorem RootData.stable (data : RootData c m h fb x y l b u side lo hi)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) (bare : Bare c h m)
    (left : Seat c h fb x l) (right : Seat c h fb y b) (active : c.active u)
    (distinct : x.1≠y.1) (eq : epoch.tree.root=.live 1 (Sentinels.Symbolic.pair u x y)) :
    Stream.Stable c h m epoch fb (.ptr side) := by
  let q := mask h (hidden c m)
  let addr := Locate.addr c
  let sl := layerSlots x l b lo
  have p := plain joint bare
  refine ⟨q,⟨?_,?_⟩,mask_keep h (hidden c m),?_⟩
  · rw [eq,root_name]
    have at_ : NavigationSidecar.At (addr 0) (sl 0) fb c.tag (Arena.project q) (paired c u x y).2 side lo hi := by
      unfold q;rw [mask_project];exact p.side data.nav
    refine ⟨sl,NavigationSidecar.At.hierarchy (addr:=addr) (slots:=sl) (t:=paired c u x y)
      at_ rfl (next:=fun _ => .nil) ?_⟩
    intro z hz
    change z∈[item c x,item c y] at hz
    rcases List.mem_cons.mp hz with one|two
    · subst z;exact left.stored p sl (by simp [sl,layerSlots,slots,name,treeNamed])
    · obtain rfl := List.mem_singleton.mp two
      exact right.stored p sl (by simp [sl,layerSlots,slots,name,treeNamed,distinct.symm])
  · rw [eq,root_nodes]
    obtain ⟨root,_,rd,_,back,_⟩ := data.link
    obtain ⟨a,ha,_,ba⟩ := left.page
    obtain ⟨b,hb,_,bb⟩ := right.page
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨root,kept_page (joint.allocated _ active) rd,back⟩,⟨a,kept_page (joint.allocated _ left.live) ha,ba⟩,
      ⟨b,kept_page (joint.allocated _ right.live) hb,bb⟩⟩
  · unfold q;rw [mask_keys]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [hidden,Finset.mem_sdiff] at this
    tauto

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
