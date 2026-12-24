module

public import DCH.Hull.ChartSlotWireTurn
import Mathlib.Tactic

/-! Only fields two and five of new merger output cells change. All original list endpoints, counts, locators, side tags, and child threads remain valid. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

abbrev Sources := Bool → List Vertex

def Scanned (H K : Rows 9) (Y : List Vertex) :=
  K.keys=H.keys ∧
    (∀i,i∉Y.map Merger.Physical.Cell.addr → K.lookup i=H.lookup i) ∧
    (∀i f,f≠5 → f≠2 → word K i f=word H i f)

def Matched (H : Rows 9) (sources : Sources) (y : Vertex) :=
  ∃d,sideTag H y d ∧ ∃x∈sources d,x.point=y.point ∧ word H y.addr 5=some (.ptr x.addr)

theorem Scanned.same (H : Rows 9) : Scanned H H [] := ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Scanned.put (live : y.addr∈H.keys) (x : Vertex) (v : Word) :
    Scanned H (marked H y.addr v (.ptr x.addr)) [y] := by
  refine ⟨by simp [marked,set_keys],?_,?_⟩
  · intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
    simp only [marked,setField,rd,Finmap.lookup_insert,Finmap.insert_insert]
    exact Finmap.lookup_insert_of_ne _ (by simpa using hi)
  · intro i f ne off
    rw [marked_read live,ite_eq_right (fun eq => ne eq.2),ite_eq_right (fun eq => off eq.2)]

theorem Scanned.append (a : Scanned H J X) (b : Scanned J K Y) : Scanned H K (X++Y) := by
  refine ⟨b.1.trans a.1,?_,fun i f h k => (b.2.2 i f h k).trans (a.2.2 i f h k)⟩
  intro i hi
  simp only [List.map_append,List.mem_append,not_or] at hi
  exact (b.2.1 _ hi.2).trans (a.2.1 _ hi.1)

theorem Scanned.tag (a : Scanned H K X) (tagged : sideTag H y side) : sideTag K y side := by
  obtain ⟨i,tag,u,v,test_⟩ := tagged
  exact ⟨i,tag,(a.2.2 _ _ (by decide) (by decide)).trans u,(a.2.2 _ _ (by decide) (by decide)).trans v,test_⟩

theorem Scanned.fields (a : Scanned H K X) {row} (src : H.lookup i=some row) :
    ∃v,K.lookup i=some v ∧ v 0=row 0 ∧ v 1=row 1 := by
  have mem : i∈K.keys := a.1.symm ▸ Finmap.mem_of_lookup_eq_some src
  obtain ⟨v,hit⟩ := Finmap.mem_iff.mp mem
  exact ⟨v,hit,by simpa [word,FingerTree.Code.read,src,hit] using a.2.2 i 0 (by decide) (by decide),
    by simpa [word,FingerTree.Code.read,src,hit] using a.2.2 i 1 (by decide) (by decide)⟩

theorem Scanned.path (a : Scanned H K X) (src : Path H Y) : Path K Y := by
  induction Y with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨row,rd,base,next,⟨point,r,x,y'⟩,tail⟩ := src
    obtain ⟨_,hit,zero,one⟩ := a.fields rd
    obtain ⟨_,ptr,fst,snd⟩ := a.fields r
    exact ⟨_,hit,zero.trans base,one.trans next,⟨_,ptr,fst.trans x,snd.trans y'⟩,ih tail⟩

theorem Scanned.thread (a : Scanned H K X) (src : Thread H n Y) : Thread K n Y :=
  ⟨src.forward.copy (fun _ _ => a.2.2 _ 1 (by decide) (by decide)),
   src.backward.copy (fun _ _ => a.2.2 _ 8 (by decide) (by decide)),src.unique,a.path src.cells⟩

theorem Scanned.hull {S} (a : Scanned H K X) (src : JoinVisibility.HullList d H S Y) :
    JoinVisibility.HullList d K S Y := ⟨a.path src.chain,src.points,src.handles⟩

theorem Scanned.matched {src : Sources} (a : Scanned H K X)
    (off : y.addr∉X.map Merger.Physical.Cell.addr) (saved : Matched H src y) : Matched K src y := by
  obtain ⟨b,tag,x,hx,hp,ptr⟩ := saved
  exact ⟨b,a.tag tag,x,hx,hp,by rw [word,FingerTree.Code.read,a.2.1 _ off];exact ptr⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
