module

public import DCH.Hull.ChartBucketRisePatchShell
import Mathlib.Tactic

/-! Read the new route and numeric extremes from the repaired root descriptor. Publish all seven changed fields on existing records. -/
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


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}

variable {s t : Mem} {left_ : Bool} {ptr tail : Word} {C : Finset ℕ}
  {old : Item α} {fs : List (Page.Frame α)} {Q : Mem → Prop}
open PairPage (identical)
open HierarchySeekMachine (flagWord)


open HierarchySeekMachine (Held)
variable {f : Shell}


def publish : Code := ops [
  .read 30 3 24,.read 24 0 24,.read 24 1 24,
  .read 24 0 16,.read 24 1 17,.read 24 2 18,.read 29 3 25,
  .write 25 0 16,.write 25 1 17,.write 29 0 18,
  .write 30 1 19,.write 30 2 19,.write 31 1 20,.write 31 2 20]

def Shell.update (f : Shell) (h : Rows 4) (p : Ports) :=
  (((h.insert f.descriptor (descRow p.first p.last f.mark)).insert f.page (f.row p.root)).insert
    f.low (endpointRow p.low (.ptr f.side))).insert f.high (endpointRow p.high .nil)

theorem publish_exec (s : Mem) (face : Face s.heap f L)
    (bind : Binding addr slot fb tag s.heap l p) (root : p.node=L.node)
    (at_ : s.reg 29=.ptr f.page) (first : s.reg 30=.ptr f.low) (last : s.reg 31=.ptr f.high)
    (input : Input s p.low p.high .nil) :
    ∃t,publish.exec s=some t ∧ t.heap=f.update s.heap p ∧ t.reg 29=.ptr f.page ∧
      t.reg 30=.ptr f.low ∧ t.reg 31=.ptr f.high ∧ t.reg 25=.ptr f.descriptor := by
  obtain ⟨j,page⟩ := face.page
  obtain ⟨u,v,desc⟩ := face.desc
  obtain ⟨_,stored⟩ := bind.nav
  obtain ⟨row,rd,_,d⟩ := stored.get.1
  have side : s.heap.lookup f.side=some (f.hdr p.node) := root ▸ face.side
  let b := ((((((s.put 24 (.ptr f.side)).put 24 (.ptr p.node)).put 24 (.ptr p.descriptor)).put 16 (.ptr p.first)).put
    17 (.ptr p.last)).put 18 (.ptr p.root)).put 25 (.ptr f.descriptor)
  let t : Mem := ⟨b.reg,f.update s.heap p⟩
  have low_ : Function.update (Function.update (endpointRow L.low (.ptr f.side)) 1 (.ptr p.low)) 2
      (.ptr p.low)=endpointRow p.low (.ptr f.side) := by funext m;fin_cases m <;> rfl
  have high_ : Function.update (Function.update (endpointRow L.high .nil) 1 (.ptr p.high)) 2
      (.ptr p.high)=endpointRow p.high .nil := by funext m;fin_cases m <;> rfl
  have desc_ : Function.update (Function.update (descRow u v f.mark) 0 (.ptr p.first)) 1
      (.ptr p.last)=descRow p.first p.last f.mark := by funext m;fin_cases m <;> rfl
  have page_ : Function.update (f.row j) 0 (.ptr p.root)=f.row p.root := by funext m;fin_cases m <;> rfl
  have toSide : endpointRow L.low (.ptr f.side) 3=.ptr f.side := rfl
  have toNav : f.hdr p.node 0=.ptr p.node := rfl
  have toDesc : f.row j 3=.ptr f.descriptor := rfl
  have lowPtr : descRow p.first p.last p.root 0=.ptr p.first := rfl
  have hiPtr : descRow p.first p.last p.root 1=.ptr p.last := rfl
  have routePtr : descRow p.first p.last p.root 2=.ptr p.root := rfl
  obtain ⟨pd,pl,ph,dl,dh,lh⟩ := f.distinct
  refine ⟨t,?_,rfl,at_,first,last,rfl⟩
  simp [publish,ops,Script.exec,Atom.exec,Store.put,first,last,at_,input.low,input.high,face.low,face.high,
    side,toSide,toNav,rd,d,bind.desc,lowPtr,hiPtr,routePtr,page,toDesc,desc,b,t,Shell.update,
    Finmap.insert_insert,Finmap.lookup_insert_of_ne _ pd,Finmap.lookup_insert_of_ne _ pl.symm,
    Finmap.lookup_insert_of_ne _ dl.symm,Finmap.lookup_insert_of_ne _ ph.symm,
    Finmap.lookup_insert_of_ne _ dh.symm,Finmap.lookup_insert_of_ne _ lh.symm,desc_,page_,low_,high_]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
