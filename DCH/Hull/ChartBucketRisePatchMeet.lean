module

public import DCH.Hull.ChartBucketRisePatchSeedWorker
import Mathlib.Tactic

/-! Two successful reads from restrictions of one heap use the same addresses. Intersect their supports without assuming a search trace. -/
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


open HierarchySeekMachine (Held)
open NavigationBuildMachine (Bounds)
open PageKeyMachine (PointAt)
variable {base : Rows 4} {slot' : α→ℕ} {e : Item α}
    {p : Row} {key_ : Key} {cut_ : Sentinels.Symbolic.RecordKeys.Cut} {f : Fin 4} {val val' : Word}


structure Meet (h k base : Rows 4) : Prop where
  read : ∀{i a b},h.lookup i=some a → k.lookup i=some b → a=b ∧ base.lookup i=some a

namespace Meet
variable (mt : Meet h k base)
include mt

theorem field (one : Held h i f val) (two : Held k i f val') :
    val=val' ∧ Held base i f val := by
  obtain ⟨_,rd,ptr⟩ := one
  obtain ⟨_,hit,key⟩ := two
  obtain ⟨rfl,both⟩ := mt.read rd hit
  exact ⟨ptr.symm.trans key,_,both,ptr⟩

theorem point (one : PointAt h i p) (two : PointAt k i p) : PointAt base i p := by
  obtain ⟨v,rd,fields⟩ := one
  obtain ⟨_,hit,_⟩ := two
  exact ⟨v,(mt.read rd hit).2,fields⟩

theorem key (one : KeyAt h fb i key_) (two : KeyAt k fb i key_) : KeyAt base fb i key_ := by
  obtain ⟨l,r,rd,lo,hi⟩ := one
  obtain ⟨l',r',hit,lo',hi'⟩ := two
  obtain ⟨eq,link⟩ := mt.read rd hit
  obtain rfl := Word.ptr.inj (show Word.ptr l=.ptr l' from congrFun eq 1)
  obtain rfl := Word.ptr.inj (show Word.ptr r=.ptr r' from congrFun eq 2)
  exact ⟨l,r,link,mt.point lo lo',mt.point hi hi'⟩

theorem cut (one : CutAt h fb i cut_) (two : CutAt k fb i cut_) : CutAt base fb i cut_ := by
  obtain ⟨l,r,aux,rd,lo,hi⟩ := one
  obtain ⟨l',r',_,hit,lo',hi'⟩ := two
  obtain ⟨eq,link⟩ := mt.read rd hit
  obtain rfl := Word.ptr.inj (show Word.ptr l=.ptr l' from congrFun eq 1)
  obtain rfl := Word.ptr.inj (show Word.ptr r=.ptr r' from congrFun eq 2)
  exact ⟨l,r,aux,link,mt.key lo lo',mt.key hi hi'⟩

theorem ref (one : Ref addr h (.tip e) i) (two : Ref addr k (.tip e) i) : Ref addr base (.tip e) i := by
  obtain ⟨l,r,x,rd,lo,hi,old⟩ := one.read
  obtain ⟨l',r',x',hit,lo',hi',new_⟩ := two.read
  obtain ⟨eq,link⟩ := mt.read rd hit
  obtain rfl := Word.ptr.inj (show Word.ptr l=.ptr l' from congrFun eq 0)
  obtain rfl := Word.ptr.inj (show Word.ptr r=.ptr r' from congrFun eq 1)
  obtain rfl := Word.ptr.inj (show Word.ptr x=.ptr x' from congrFun eq 2)
  refine ⟨l,r,x,link,(mt.read lo lo').2,(mt.read hi hi').2,?_⟩
  cases old with
  | tip cell =>
    cases new_ with
    | tip cell' => exact .tip (mt.read cell cell').2

theorem bound (one : Bounds addr slot fb tag h e) (two : Bounds addr slot' fb tag k e) :
    Bounds addr slot fb tag base e := by
  obtain ⟨a,b,d,page,head,low,high,left,right,lv,rv⟩ := one.get
  obtain ⟨a',b',d',page',head',low',high',left',right',_,_⟩ := two.get
  obtain rfl := Word.ptr.inj (mt.field page page').1
  obtain rfl := Word.ptr.inj (mt.field head head').1
  obtain rfl := Word.ptr.inj (mt.field high high').1
  have eq := Word.ptr.inj (mt.field low low').1
  rw [←eq] at left'
  refine ⟨?_,a,b,d,(mt.field page page').2,(mt.field head head').2,(mt.field low low').2,
    (mt.field high high').2,mt.cut left left',mt.cut right right',lv,rv⟩
  intro v mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨row,i,rd,ptr,old⟩ := one.indexed _ List.mem_cons_self
  obtain ⟨_,j,hit,edge,new_⟩ := two.indexed _ List.mem_cons_self
  obtain ⟨rfl,link⟩ := mt.read rd hit
  obtain rfl := Word.ptr.inj (ptr.symm.trans edge)
  exact ⟨row,i,link,ptr,mt.ref old new_⟩

end Meet

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
