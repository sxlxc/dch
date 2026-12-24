module

public import DCH.Hull.ChartBucketRisePatchPublish
import Mathlib.Tactic

/-! The published root supplies historical navigation, numeric routing, and the terminal child interface expected by the next ancestor. -/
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

open PageResidentMachine (item)

structure Mounted (h : Rows 4) (f : Shell) (p : Ports) : Prop extends Face h f p where
  read : h.lookup f.page=some (f.row p.root)
  descriptor : h.lookup f.descriptor=some (descRow p.first p.last f.mark)

theorem Face.publish (old : Face h f L) (eq : p.node=L.node) :
    Effect h (f.update h p) f.mutable ∧ Mounted (f.update h p) f p := by
  let k := f.update h p
  obtain ⟨pd,pl,ph,dl,dh,lh⟩ := f.distinct
  have root : k.lookup f.page=some (f.row p.root) := by
    rw [show k=f.update h p from rfl,Shell.update,Finmap.lookup_insert_of_ne _ ph,
      Finmap.lookup_insert_of_ne _ pl,Finmap.lookup_insert]
  have desc : k.lookup f.descriptor=some (descRow p.first p.last f.mark) := by
    rw [show k=f.update h p from rfl,Shell.update,Finmap.lookup_insert_of_ne _ dh,
      Finmap.lookup_insert_of_ne _ dl,Finmap.lookup_insert_of_ne _ pd.symm,Finmap.lookup_insert]
  have l : k.lookup f.low=some (endpointRow p.low (.ptr f.side)) :=
    (Finmap.lookup_insert_of_ne _ lh).trans (Finmap.lookup_insert _)
  have u : k.lookup f.high=some (endpointRow p.high .nil) := Finmap.lookup_insert _
  have same (i) (hi : i∉f.mutable) : k.lookup i=h.lookup i := by
    simp only [Shell.mutable,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [show k=f.update h p from rfl,Shell.update,Finmap.lookup_insert_of_ne _ hi.2.2.2,
      Finmap.lookup_insert_of_ne _ hi.2.2.1,Finmap.lookup_insert_of_ne _ hi.1,Finmap.lookup_insert_of_ne _ hi.2.1]
  have live : f.mutable ⊆ h.keys := Finset.subset_union_left.trans old.live
  have shape : k.keys=h.keys := by
    ext i
    by_cases hi : i∈f.mutable
    · have sub : f.mutable ⊆ k.keys :=
        Finset.insert_subset (Finmap.mem_of_lookup_eq_some root)
          (Finset.insert_subset (Finmap.mem_of_lookup_eq_some desc)
            (Finset.insert_subset (Finmap.mem_of_lookup_eq_some l)
              (Finset.singleton_subset_iff.mpr (Finmap.mem_of_lookup_eq_some u))))
      exact iff_of_true (sub hi) (live hi)
    simp only [Finmap.mem_keys,Finmap.mem_iff,same _ hi]
  have preserve (i) (hi : i∈f.anchors) : k.lookup i=h.lookup i :=
    same _ (Finset.disjoint_left.mp f.fixed hi)
  obtain ⟨r,read_,at_⟩ := old.header
  refine ⟨⟨shape,same⟩,⟨⟨⟨_,root⟩,⟨_,_,desc⟩,⟨_,(preserve _ ?_).trans read_,at_⟩,
    (preserve _ ?_).trans (eq ▸ old.side),l,u,(preserve _ ?_).trans old.mark⟩,root,desc⟩⟩ <;>
    simp [Shell.anchors]

theorem Face.sidecar (face : Face h f p) (view : Binding addr slot fb tag h l p) :
    NavigationSidecar.At addr slot fb tag h ⟨f.arity,l⟩ f.side f.low f.high := by
  obtain ⟨_,nav⟩ := view.nav
  refine ⟨_,_,_,face.side,nav,⟨_,_,.ptr f.side,?_,view.low,view.low⟩,⟨_,_,.nil,?_,view.high,view.high⟩,
    ⟨_,face.low,rfl⟩,view.valid⟩
  · have cast : ((Physical.Entry.cutTag (.key l.low)).val:ℝ)=0 := by norm_num [Physical.Entry.cutTag]
    rw [cast];exact face.low
  · have cast : ((Physical.Entry.cutTag (.key l.high)).val:ℝ)=0 := by norm_num [Physical.Entry.cutTag]
    rw [cast];exact face.high

theorem Mounted.tip (m : Mounted h f p) (v : Binding addr slot fb tag h l p) :
    Ref id h (.tip (item f.page l)) f.descriptor :=
  ⟨_,_,_,m.descriptor,v.lower,v.upper,.tip m.mark⟩

theorem Mounted.bounds (m : Mounted h f p) (v : Binding addr slot fb tag h l p)
    {slots : ℕ→ℕ} (at_ : slots f.page=f.low) :
    Bounds id slots fb tag h (item f.page l) := by
  obtain ⟨_,_,_,_,_,lo,hi,_⟩ := (m.toFace.sidecar v).get
  have ref := m.tip v
  constructor
  · intro e mem
    obtain rfl : e=item f.page l := by simpa [PageCollectMachine.items] using mem
    exact ⟨_,_,m.read,rfl,ref⟩
  · simp only [item,id_eq,at_]
    exact ⟨f.header,f.side,f.high,⟨_,m.read,rfl⟩,m.header,⟨_,m.side,rfl⟩,⟨_,m.side,rfl⟩,lo,hi,v.valid⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
