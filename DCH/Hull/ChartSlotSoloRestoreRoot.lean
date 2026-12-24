module

public import DCH.Hull.ChartSlotSoloRestoreLower
import Mathlib.Tactic

/-! Recover the full reusable Root invariant on the same physical header, including both horizontal links and a complete vertical path to the original terminal cell for each exposed vertex. -/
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

theorem Second.upperDir (snd : Second outside ok b U V W P Q L R z zs) :
    FingerTree.Code.read W root 0=some (.ptr fork.fork.topDir) ∧
    FingerTree.Code.read W root 3=some (.ptr child) := by
  have hx : x∈fork.fork.upper := by rw [snd.active];simp
  have origin := (ok.cover outside hx).2.2
  have keep := snd.body.more (read_live origin)
  exact ⟨(keep _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans origin,
    (keep _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans (ok.toChild outside)⟩

theorem Second.upperPaths (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Paths W root (P++Upper.above zs++Q) := by
  intro v hv
  have at_ := snd.links outside src pt
  have current := at_ v hv
  obtain ⟨h,hh,point,link⟩ := current.down
  obtain ⟨n,path⟩ := snd.lowerPaths outside src lhs rhs single pt h hh
  have same : h.base=v.base := (ok.body.handles _ hh).trans
    ((congrArg d.base point).trans current.base.symm)
  rw [same] at path
  have visible : v.point∈(Upper.side (if side then S else T)).visible := by
    rw [Upper.visible,←(snd.hull outside src pt).points]
    exact List.mem_map_of_mem hv
  obtain ⟨dir,edge⟩ := snd.upperDir outside
  have name := published (snd.updated outside src pt).1 dir visible current.handle
  exact ⟨_,snd.body.counted.step (fun _ h => (at_ _ h).parent) hv link (name.portal false edge) path⟩

def Second.current (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Root d W (if side then S else T) (.ptr root) :=
  ⟨root,P++Upper.above zs++Q,rfl,snd.body.counted.chain,snd.hull outside src pt,
    snd.body.counted.count,snd.upperPaths outside src lhs rhs single pt⟩

theorem Trace.current {s} (path : Trace fork x p side outside s b W)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Nonempty (Root d W (if side then S else T) (.ptr root)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := path.records
  exact ⟨snd.current outside src lhs rhs single pt⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
