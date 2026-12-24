module

public import DCH.Hull.ChartSlotSoloWindow
import Mathlib.Tactic

/-! Each new occurrence is a distinct fresh row. The packet stores the stable base, public handle, owning node and a link to the real occurrence on the sibling thread. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

structure Issued (q : Model) (d : JoinDelete.Physical.Directory) (K : Rows 9)
    (node : ℕ) (x : Cell) : Prop where
  stable : x.base=d.base x.point
  parent : FingerTree.Code.read K x.addr 2=some (.ptr node)
  handle : FingerTree.Code.read K x.addr 3=some (.ptr (q.loc x.point))
  lower : ∃j,FingerTree.Code.read K x.addr 5=some (.ptr j) ∧
      FingerTree.Code.read K j 0=some (.ptr x.base)

def Belongs (q : Model) (H : Rows 9) (node : ℕ) (y : Cell) :=
  ∃child Y,FingerTree.Code.read H node (Merger.Physical.SharedHandle.side (!q.right))=some (.ptr child) ∧
    Thread H child Y ∧ y∈Y

def Attached (q : Model) (H K : Rows 9) (node : ℕ) (xs : List Cell) :=
  ∀x∈xs,∃y,Belongs q H node y ∧ y.point=x.point ∧ FingerTree.Code.read K x.addr 5=some (.ptr y.addr)

structure Built (q : Model) (d : JoinDelete.Physical.Directory) (H K : Rows 9)
    (node : ℕ) (ps : List Point) (w : Word) : Prop where
  contents : ∃xs : List Cell,w=Merger.Physical.head xs ∧ Merger.Physical.Chain K 1 xs ∧
    xs.map Cell.point=ps ∧ (xs.map Cell.addr).Nodup ∧
    (∀x∈xs,x.addr∉H.keys ∧ Issued q d K node x) ∧ Attached q H K node xs

theorem Built.empty (q : Model) (d : JoinDelete.Physical.Directory) (H : Rows 9) (node : ℕ) :
    Built q d H H node [] .nil := ⟨[],rfl,trivial,rfl,by simp,by simp,by simp [Attached]⟩

theorem Built.packet (a : Built q d H K node ps w) : JoinDelete.Physical.ForkPath.Packet d K ps w := by
  obtain ⟨xs,first,chain,pts,_,links,_⟩ := a.contents
  exact ⟨xs,first,chain,pts,fun x hx => (links x hx).2.stable⟩

theorem Built.add (prior : Built q d H J node ps w) (pair : Pair q d J x y v tail)
    (child : Belongs q H node y) (before : H.keys⊆J.keys) (reserved : ∀i∈q.es.map Item.addr,i∈H.keys) :
    Built q d H (push J y.base node (q.loc x.point) y.addr w) node (x.point::ps) (.ptr (newest J)) := by
  let K := push J y.base node (q.loc x.point) y.addr w
  let c : Cell := ⟨newest J,y.base,x.point⟩
  obtain ⟨xs,first,chain,pts,unique,links,children⟩ := prior.contents
  have change := Marked.one pair node w
  have row_ : K.lookup c.addr=some (row y.base node (q.loc x.point) y.addr w) := push_cell pair.active
  have old {i f z} (rd : FingerTree.Code.read J i f=some z) (off : i∈H.keys → f≠2) :
      FingerTree.Code.read K i f=some z := by
    refine (change.same i (Merger.Physical.SharedHandle.Retained.read_live rd) f ?_).trans rd
    · by_cases still : i∈H.keys
      · exact .inr (off still)
      · exact .inl (fun hit => still (reserved i (by
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
          exact change.handles p hp)))
  have coord : Merger.Physical.Base K c := by
    obtain ⟨r,hit,xx,yy⟩ := pair.payload.2
    have a : FingerTree.Code.read J y.base 0=some (.scalar x.point.1) :=
      Option.map_eq_some_iff.mpr ⟨_,hit,by rw [←pair.point];exact xx⟩
    have b : FingerTree.Code.read J y.base 1=some (.scalar x.point.2) :=
      Option.map_eq_some_iff.mpr ⟨_,hit,by rw [←pair.point];exact yy⟩
    obtain ⟨r',lk,x'⟩ := Option.map_eq_some_iff.mp (old a (fun _ => by decide))
    exact ⟨r',lk,x',by simpa [FingerTree.Code.read,lk] using old b (fun _ => by decide)⟩
  refine ⟨c::xs,rfl,⟨_,row_,rfl,first,coord,change.chain chain⟩,by simp [c,pts],?_,?_,?_⟩
  · refine List.nodup_cons.mpr ⟨?_,unique⟩
    exact fun hit => fresh J (Merger.Physical.Chain.live chain _ hit)
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|inXs
    · exact ⟨fun hit => fresh _ (before hit),pair.base,
        Option.map_eq_some_iff.mpr ⟨_,row_,rfl⟩,Option.map_eq_some_iff.mpr ⟨_,row_,rfl⟩,
        y.addr,Option.map_eq_some_iff.mpr ⟨_,row_,rfl⟩,old pair.payload.1 (fun _ => by decide)⟩
    · obtain ⟨off,stable,parent,handle,j,lower,base⟩ := links z inXs
      exact ⟨off,stable,old parent (fun m => (off m).elim),old handle (fun _ => by decide),
        j,old lower (fun _ => by decide),old base (fun _ => by decide)⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|inXs
    · exact ⟨y,child,pair.point,Option.map_eq_some_iff.mpr ⟨_,row_,rfl⟩⟩
    obtain ⟨u,occ,pt,link⟩ := children z inXs
    exact ⟨u,occ,pt,old link (fun _ => by decide)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
