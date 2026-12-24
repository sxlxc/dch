module

public import DCH.Hull.ChartBucketFitLeaf
import Mathlib.Tactic

/-! Splice a new entry at the actual searched cursor. The two possible
orders preserve the descriptor bijection. The resulting child table
can be used after packing with any allocator-chosen list cell. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}

def Aligned (c : Config) (h : Rows 6) (fb : Row) (z : Parent) (a : Layout) :=
  List.Forall₂ (Located c h fb a.slot) a.children (PageCollectMachine.items (store c z).dir)

open NavigationRepairFocus (prior following)
theorem focus {z : Parent} {a : Layout} (old : Table c h q fb z a) (x : Leaf) (align : Aligned c k fb z a) :
    let f := focusAt c z x
    let rel := Located c k fb a.slot
    ∃pre p post,a.children=pre++p::post ∧ List.Forall₂ rel pre (prior f.path) ∧
      rel p f.entry ∧ List.Forall₂ rel post (following f.path) := by
  have named := Page.seek_named c.tag (treeNamed c.tag 0) x z.2.dir []
  simp only [List.map_nil] at named
  have focus_ : ((store c z).dir.seek (Key.named c.tag x) []).ret.1=focusAt c z x :=
    congrArg (fun u => u.ret.1) named
  have eq := (NavigationRepairFocus.edit_order (Key.named c.tag x) (store c z) old.canonical
    (focusAt c z x).entry (focusAt c z x).entry).1
  rw [focus_] at eq
  unfold Aligned at align
  rw [eq] at align
  exact splitAt align


theorem lift_wire {slot : Named→ℕ} (wire : Wire c h fb slot d e) (keep : Preserves h k) :
    Wire c k fb slot d e :=
  ⟨wire.1.mono (NavigationSpliceRepack.projected keep),wire.2.mono (NavigationSpliceRepack.projected keep)⟩

def MapAfter (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (h : Rows 6) :=
  ∀j,List.Forall₂ (Located post h fb
    (Function.update a.slot (epoch.tree.fresh+1) r.loc)) (joined r j) (entries c epoch x z o) ∧
    ((joined r j).map Cell.descriptor).Nodup

theorem order_splice (made : Allocated c epoch fb q m x (site c x z).entry.data n i o s t post b q')
    (unused : ¬c.active (epoch.tree.fresh+1)) (prior_ : Preserves source q)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (old : Table c s.heap source fb z a) (extra : Fin 16→Word)
    {A : Finset ℕ} (live : A⊆s.heap.keys)
    (align : Aligned c (masked a (c.page z.1) s.heap A) fb z a)
    (keys : Preserves source (masked a (c.page z.1) s.heap A)) :
    ∃r,Prepared c post epoch fb x z o a r (t.extend extra) ∧ MapAfter c post epoch fb x z o a r (masked a (c.page z.1) t.heap A) ∧
      Seat post (masked a (c.page z.1) t.heap A) fb (epoch.tree.fresh+1,x) r.loc ∧
      List.Forall₂ (Wire post (masked a (c.page z.1) t.heap A) fb (flags a r epoch))
        r.descriptors (entries c epoch x z o) := by
  let addr := c.page z.1
  let f := focusAt c z x
  let index := epoch.tree.fresh+1
  let heap := masked a addr t.heap A
  have subset : Preserves heap t.heap := fun _ _ rd => a.subset _ _ _ _ (mask_keep _ _ _ _ rd)
  obtain ⟨_,_,leaf,_,_⟩ := made.fresh
  have before := made.before
  have keep : Preserves (masked a addr s.heap A) heap := NavigationSpliceRepack.hide (a.mono addr before) A.toList
  have g : Growth c post index := ⟨unused,leaf.active,leaf.tag,leaf.address,leaf.heads⟩
  have ext_ : Extension c post (masked a addr s.heap A) heap index :=
    ⟨leaf.tag,leaf.address,unused,keep⟩
  obtain ⟨l,use⟩ := made.support
  have supported : LeafPage.Available c.tag fb heap x (post.page index) l := by
    apply use source _ prior_ input
    · exact fun j row hit => keep j row (keys _ _ hit)
    · intro j new_
      rw [show heap=mask (a.kept addr t.heap) A from rfl,PairPage.mask_lookup,ite_eq_right (fun hj => new_ (live hj))]
      exact a.outside _ _ (fun hit => new_ (old.live _ hit))
  obtain ⟨pre,p,rest,eq,lt,hit,rt⟩ := focus old x align
  obtain ⟨d,e,row,added,rd,first,rv,second,target,lower,upper⟩ := made.ordered
  have cursor : p.descriptor=d := by
    apply owner (h:=masked a addr s.heap A) (k:=t.heap)
      (show Extension c post (masked a addr s.heap A) t.heap index from
        ⟨leaf.tag,leaf.address,unused,fun _ _ h => subset _ _ (keep _ _ h)⟩)
      hit (show f.entry.data.1=(site c x z).entry.data.1 from rfl)
    exact ⟨_,LeafPage.data rd,first⟩
  subst d
  obtain ⟨l',new_⟩ := made.added
  obtain ⟨seat,ptr⟩ := fresh_seat g.tag supported new_ subset ⟨_,LeafPage.data rv,second⟩
  let r : Splice := ⟨pre,p,rest,older o p.descriptor e,newer o p.descriptor e,l⟩
  have fresh : Wire post heap fb (slots a.slot index l) e (arg c epoch x) :=
    new_wire (h:=t.heap) leaf.tag x supported subset ⟨_,LeafPage.data rv,second⟩
  have previous : Wire post heap fb (slots a.slot index l) p.descriptor f.entry := extend ext_ hit
  obtain ⟨one,two⟩ := wire_both o previous fresh
  have wire : List.Forall₂ (Wire post heap fb (slots a.slot index l))
      r.descriptors (entries c epoch x z o) :=
    List.rel_append (extend_list ext_ lt) (.cons one (.cons two (extend_list ext_ rt)))
  obtain ⟨image,n,res⟩ := old.resident
  obtain ⟨header,read,link⟩ := old.head
  have nd := old.distinct
  have measured := old.measured
  have ban := absent g align keep seat ptr
  rw [eq] at nd measured ban
  have budget : a.ordinary.length+a.history.length≤5+30*z.2.arity := by
    have ordinary := old.ordinary
    have history := old.history
    have nodes := NavigationCanonical.measured (store c z).dir
    have num := old.alignment.length_eq.symm.trans old.measured
    rw [num] at nodes
    clear * - ordinary history nodes
    omega
  refine ⟨r,⟨eq,budget,⟨image,n,NavigationSpliceRepack.lift res (NavigationSpliceRepack.hide before _)⟩,
    Split.Log.spine old.spine before,⟨header,before _ _ read,link⟩,unique nd,?_,?_,?_,?_,lift_wire one (mask_keep _ _),
      lift_wire two (mask_keep _ _),List.Forall₂.imp (fun _ _ w => lift_wire w (mask_keep _ _)) wire⟩,?_,seat,wire⟩
  · have len := wire.length_eq
    simp only [r,Splice.descriptors,List.length_append,List.length_map,List.length_cons] at len measured
    change (entries c epoch x z o).length=_
    rw [←len]
    omega
  · change (t.extend extra).reg (Fin.castAdd 16 0)=_
    simp only [Store.extend,Fin.addCases_left];exact target
  · change (t.extend extra).reg (Fin.castAdd 16 1)=_
    simp only [Store.extend,Fin.addCases_left];exact lower
  · change (t.extend extra).reg (Fin.castAdd 16 2)=_
    simp only [Store.extend,Fin.addCases_left];exact upper
  · intro j
    have loc : Located post heap fb (Function.update a.slot index l) ⟨j,e⟩ (arg c epoch x) := by
      refine ⟨(index,x),?_,?_,ptr⟩
      · simp only [arg,PairPage.item,PairPage.name,g.tag,index]
      · rw [Function.update_self];exact seat
    obtain ⟨low,high⟩ := placed o j (g.located hit keep) loc
    refine ⟨List.rel_append (g.list lt keep) (.cons low (.cons high (g.list rt keep))),?_⟩
    simp only [r,joined,NavigationOverflow.newCells,List.map_append,List.map_cons] at nd ban ⊢
    exact nodup o nd ban

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
