module

public import DCH.Hull.ChartSlotSoloRestore
import Mathlib.Tactic

/-! Compose the lower edit's newly installed locator with its actual sibling path. This proves a fresh vertical path for every lower occurrence in the final heap. -/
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

theorem Second.sibling_path (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B) (pt : x.point=p) :
    Paths W (sibling side l r) (Wire.pair A B (!side)) := by
  have initial : Paths H (sibling side l r) (Wire.pair A B (!side)) := by
    cases side
    · exact rhs
    · exact lhs
  obtain ⟨hull,_⟩ := peer src side
  intro v hv
  obtain ⟨n,path⟩ := initial v hv
  refine ⟨n,snd.keeps outside path ?_⟩
  have hx : x∈fork.fork.upper := by rw [snd.active];simp
  obtain ⟨s,hit,a,b⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hv).2
  obtain ⟨w,rd,u,t⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload fork.parent.level.cells hx).2
  have old := fork.extends_ _ _ hit
  rw [fork.fork.upperHull.handles x hx,pt] at rd
  intro eq
  rw [eq,rd] at old
  cases old
  exact Wire.other_source hull outside v hv ((Prod.ext
    (Word.scalar.inj (a.symm.trans u)) (Word.scalar.inj (b.symm.trans t))).trans pt)

theorem Second.lowerDir (snd : Second outside ok b U V W P Q L R z zs) :
    FingerTree.Code.read W child 0=some (.ptr fork.fork.childDir) := by
  obtain ⟨_,sent⟩ := res.issued.old
  have before : FingerTree.Code.read K child 0=some (.ptr fork.fork.childDir) :=
    Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩
  have mid := (sent.fixed (f:=0) (by decide)).trans before
  exact (snd.body.more (read_live ok.patch.count) _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans
    ((ok.patch.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans
      ((res.result.heap.same _ (read_live mid) _ (.inr (by decide)) (.inr (by decide))).trans mid))

theorem Second.lowerPaths (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Paths W child (pre++xs++post) := by
  intro v hv
  let q := model res.issued outside
  have current := snd.below outside hv
  obtain ⟨h,hh,point,link⟩ := snd.recover outside src single pt hv
  obtain ⟨n,path⟩ := snd.sibling_path outside src lhs rhs pt h hh
  have same : h.base=v.base := ((peer src side).1.handles _ hh).trans
    ((congrArg d.base point).trans current.stable.symm)
  rw [same] at path
  have visible : v.point∈q.output.visible := by
    rw [q.shown]
    change v.point∈UpperChain (if side then S else T)
    rw [←ok.body.points];exact List.mem_map_of_mem hv
  have loc : FingerTree.Code.read W v.addr 3=some (.ptr (locate q.survivors v.point)) := by
    rw [Model.stable (initial res.issued outside) (q.shown ▸ visible)]
    exact current.handle
  have name := published (snd.carry outside) (snd.lowerDir outside) visible loc
  have portal : Portal W child v.addr (sibling side l r) :=
    name.portal (!side) (snd.edge outside src pt)
  exact ⟨_,(snd.lower outside).step (fun _ h => (snd.below outside h).parent) hv link portal path⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
