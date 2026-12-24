module

public import DCH.Hull.ChartBucketRisePatchCase
import Mathlib.Tactic

/-! A stable operand determines its exact ports from the resident heap. Use this uniqueness to restrict all sibling references to the protected part of an edit. -/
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


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

open NavigationBuildMachine (Bounds)
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationTraversal (Canonical)
open QueryPageMachine (directory)
variable {root : ℕ}

open HierarchySeekMachine (Held)
variable {e : Item α} {pin' : Ports} {slot' : α→ℕ} {g : Rows 4}

theorem pin_exists (bound : Bounds addr slot fb tag h e) (node : ℕ) :
    ∃p : Ports,p.node=node ∧ Pin addr slot fb tag h e p (slot e.data) := by
  obtain ⟨_,d,rd,link,ref⟩ := bound.indexed e List.mem_cons_self
  obtain ⟨hd,side,hi,page,base_,low,high,lower,upper,vl,vr⟩ := bound.get
  have cut := lower
  obtain ⟨l,_,_,ll,kl,_⟩ := lower
  obtain ⟨r,_,_,rr,kr,_⟩ := upper
  obtain ⟨first,last,root,dd,fl,lr,dir⟩ := ref.read
  exact ⟨⟨node,d,l,r,first,last,root⟩,rfl,⟨rfl,dd,fl,lr,dir,kl,kr,cut,vl,vr⟩,
    ⟨_,rd,link⟩,hd,side,hi,page,base_,low,high,⟨_,ll,rfl⟩,⟨_,rr,rfl⟩⟩

theorem Pin.mono (old : Pin addr slot fb tag h e p i) (keep : Kept h k) :
    Pin addr slot fb tag k e p i := by
  obtain ⟨a,b,d,page,side_,low,high,lo,hi⟩ := old.pair
  exact ⟨old.supply.mono keep,old.ptr.mono keep,a,b,d,page.mono keep,side_.mono keep,
    low.mono keep,high.mono keep,lo.mono keep,hi.mono keep⟩

theorem Pin.unique (one : Pin addr slot fb tag h e p i) (two : Pin addr slot' fb tag h e pin' j)
    (same : p.node=pin'.node) : p=pin' ∧ i=j := by
  have desc := Word.ptr.inj (Carry.field_unique one.ptr two.ptr)
  have dd := one.supply.desc
  rw [desc] at dd
  have shape := Option.some.inj (dd.symm.trans two.supply.desc)
  have first : p.first=pin'.first := Word.ptr.inj (congrFun shape 0)
  have last : p.last=pin'.last := Word.ptr.inj (congrFun shape 1)
  have root : p.root=pin'.root := Word.ptr.inj (congrFun shape 2)
  obtain ⟨a,b,d,page,head,low,high,left,right⟩ := one.pair
  obtain ⟨a',b',d',page',head',low',high',left',right'⟩ := two.pair
  obtain rfl := Word.ptr.inj (Carry.field_unique page page')
  obtain rfl := Word.ptr.inj (Carry.field_unique head head')
  obtain rfl := Word.ptr.inj (Carry.field_unique low low')
  obtain rfl := Word.ptr.inj (Carry.field_unique high high')
  have lo := Word.ptr.inj (Carry.field_unique left left')
  have hi := Word.ptr.inj (Carry.field_unique right right')
  refine ⟨?_,rfl⟩
  cases p;cases pin'
  simp only [Ports.mk.injEq]
  exact ⟨same,desc,lo,hi,first,last,root⟩

theorem Pin.restrict (old : Pin addr slot fb tag h e p i)
    (bound : Bounds addr slot' fb tag k e) (prior : Kept h g) (current : Kept k g) :
    Pin addr slot' fb tag k e p i := by
  obtain ⟨q,same,now⟩ := pin_exists bound p.node
  obtain ⟨eq,ident⟩ := (old.mono prior).unique (now.mono current) same.symm
  rw [eq,ident];exact now

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
