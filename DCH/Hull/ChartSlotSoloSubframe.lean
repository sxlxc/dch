module

public import DCH.Hull.ChartSlotSoloCaller
import Mathlib.Tactic

/-! The caller frame survives the exact singleton execution. Both first-return backlinks and the terminal cut are covered by the frame. -/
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

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}
open Merger.Physical (Extends)

variable {D : Rows 9} {s : Descent.Machine}

/-- The untouched subheap need only be disjoint from the selected leaf, its occurrence
and the point's underlying row. Two-level merger creation is fresh over the whole subheap. -/
structure Private (fork : Mounted H K d S T A B l r child leaf root) (D : Rows 9)
    (p : Point) (side : Bool) : Prop where
  part : Extends D H
  base : d.base p∉D
  head : (if side then r else l)∉D
  occurrence : ∀e∈Wire.pair A B side,e.point=p → e.addr∉D

theorem Private.protected_ (fr : Private fork D p side) (source : Wire.Solo H d A B l r p side)
    (hx : x∈fork.fork.upper) (pt : x.point=p) (hi : i∈D) :
    Descent.Protected K [i] x.addr 2 := by
  obtain ⟨top,_,y,hy,point,edge⟩ := (fork.high _ hx).1
  cases top with
  | true => cases hy
  | false =>
    change y∈fork.fork.lower at hy
    obtain ⟨choice,_,f,hf,fp,link⟩ := (fork.low _ hy).1
    have q := fp.trans (point.trans pt)
    obtain ⟨rfl,base⟩ := source.2 _ _ hf q
    have inH := JoinDelete.Physical.JoinFork.extends_mem fr.part hi
    have absent {a} (h : a∉D) : a∉[i] := by
      simp only [List.mem_singleton];intro eq;exact h (eq.symm ▸ hi)
    exact .next edge (by
      simp only [List.mem_singleton];intro eq
      exact fork.fresh_ _ (fork.lower (List.mem_map_of_mem hy)) (eq.symm ▸ inH))
      (.next link (absent (fr.occurrence _ hf q))
        (.done (Merger.Physical.SourceSplice.Extends.read fork.extends_ base.origin.1.level)
          (absent fr.head)))

theorem Second.copies (snd : Second outside ok b U V W P Q L R z zs)
    (fr : Private fork D p side) (source : Wire.Solo H d A B l r p side)
    (pt : x.point=p) : Extends D W := by
  have hx : x∈fork.fork.upper := by rw [snd.active];simp
  obtain ⟨_,sent⟩ := res.issued.old
  intro i row rd
  have hi := Finmap.mem_of_lookup_eq_some rd
  have off := fr.protected_ source hx pt hi
  have fresh := JoinDelete.Physical.JoinFork.extends_mem fr.part hi
  have same (f : Fin 9) : FingerTree.Code.read W i f=some (row f) := by
    have prior : FingerTree.Code.read K i f=some (row f) :=
      Option.map_eq_some_iff.mpr ⟨_,fork.extends_ i _ (fr.part i _ rd),rfl⟩
    rw [snd.framed outside i fresh]
    by_cases diff : f=6
    · subst f
      obtain ⟨_,_,_,_,change,installed,out,_⟩ := sent.result
      have term := installed.bottom
      have ne : i≠d.base p := fun e => fr.base (e ▸ hi)
      rw [out.updated,Descent.unlink_read term.origin.1 (Descent.Vertical.bottom term)]
      simpa [ne] using (change.same i 6 (by decide)).trans prior
    exact (sent.protected_ off _ List.mem_cons_self f diff).trans prior
  obtain ⟨u,lk,_⟩ := Option.map_eq_some_iff.mp (same 0)
  have eq : u=row := by
    funext f
    exact Option.some.inj ((show FingerTree.Code.read W i f=some (u f) from
      Option.map_eq_some_iff.mpr ⟨_,lk,rfl⟩).symm.trans (same f))
  exact eq ▸ lk

theorem Second.grows (snd : Second outside ok b U V W P Q L R z zs) :
    K.keys ⊆ W.keys := by
  intro i hi
  have inM : i∈M.keys := by
    rw [ok.patch.keys];exact res.result.heap.live (res.issued.same.symm ▸ hi)
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp inM
  have old : FingerTree.Code.read M i 0=some (row 0) := Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩
  exact read_live ((snd.body.more inM 0 ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans old)

theorem Trace.copies (path : Trace fork x p side outside s b W) (fr : Private fork D p side)
    (source : Wire.Solo H d A B l r p side) (pt : x.point=p) : Extends D W ∧ K.keys ⊆ W.keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := path.records
  exact ⟨snd.copies outside fr source pt,snd.grows outside⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
