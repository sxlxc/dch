module

public import DCH.Hull.ChartBucketRisePatchFitHierarchy
import Mathlib.Tactic

/-! Navigation pointers identify a unique set of page ports. A mounted directory and the editable shape therefore agree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {A B : Finset ℕ} {p q : Ports} {f g : Shell}

theorem Foot.ports_unique
    (old : Foot addr (Pin addr slot fb tag h) h l p A)
    (seen : Foot addr (Pin addr slot fb tag h) h l q B)
    (entry_ : p.node=q.node) : p=q := by
  induction old generalizing q B with
  | tip _ pin =>
    cases seen with
    | tip _ other => exact (pin.unique other entry_).1
  | @fork l r L R _ _ n d x y _ _ current _ desc _ _ _ il ir =>
    generalize shape : Page.link l r=t at seen
    cases seen with
    | tip => cases shape
    | @fork _ _ L' R' _ _ n' d' x' y' left right next _ desc' _ _ _ =>
      obtain ⟨_,_,_,_,rfl,rfl⟩ := Page.fork.inj shape
      change n=n' at entry_
      subst n'
      have eq := Option.some.inj (current.nav.symm.trans next.nav)
      have dl : L.node=L'.node := Word.ptr.inj (congrFun eq 2)
      have dr : R.node=R'.node := Word.ptr.inj (congrFun eq 3)
      have dd : d=d' := Word.ptr.inj (congrFun eq 1)
      subst d'
      have root : y=y' := Word.ptr.inj (congrFun (Option.some.inj (desc.symm.trans desc')) 2)
      rw [il left dl,ir right dr,root]

theorem Face.certify
    (old : Face h f p)
    (visible : Mounted h g q)
    (same : f.page=g.page)
    (left : Foot addr (Pin addr slot fb tag h) h l p A)
    (right : Foot addr (Pin addr slot fb tag h) h l q B) :
    Mounted h f p := by
  obtain ⟨root,read⟩ := old.page
  have read' := read
  rw [same] at read'
  have page_ := Option.some.inj (read'.symm.trans visible.read)
  have root_ : root=q.root := Word.ptr.inj (congrFun page_ 0)
  have head : f.header=g.header := Word.ptr.inj (congrFun page_ 1)
  have desc : f.descriptor=g.descriptor := Word.ptr.inj (congrFun page_ 3)
  have header := old.header
  rw [head] at header
  have side_ := Word.ptr.inj (Carry.field_unique header visible.header)
  have nav := old.side
  rw [side_] at nav
  have node_ : p.node=q.node := Word.ptr.inj (congrFun (Option.some.inj (nav.symm.trans visible.side)) 0)
  obtain rfl := left.ports_unique right node_
  obtain ⟨_,_,hit⟩ := old.desc
  rw [desc] at hit
  have mark_ : f.mark=g.mark :=
    Word.ptr.inj (congrFun (Option.some.inj (hit.symm.trans visible.descriptor)) 2)
  rw [root_] at read
  exact ⟨old,read,by rw [desc,mark_];exact visible.descriptor⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
