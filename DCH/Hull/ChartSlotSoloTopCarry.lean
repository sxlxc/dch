module

public import DCH.Hull.ChartSlotSoloTopFrame
import Mathlib.Tactic

/-! The same heap represents the lower merger after the upper call. The child pointer and its scalar count rule out a directory alias without a register assumption. -/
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

theorem Resident.toChild (ok : Resident outside res pre post xs y u M) :
    FingerTree.Code.read M root 3=some (.ptr child) := by
  obtain ⟨v,sent⟩ := res.issued.old
  have rd : FingerTree.Code.read K root 3=some (.ptr child) :=
    Option.map_eq_some_iff.mpr ⟨_,fork.parent.data,rfl⟩
  have mid := (sent.fixed (f:=3) (by decide)).trans rd
  exact (ok.patch.same _ _ (by decide) (by decide) (by decide) (.inr (by decide))
    (.inr (by decide))).trans
    ((res.result.heap.same _ (read_live mid) _ (.inr (by decide)) (.inr (by decide))).trans mid)

theorem Resident.fresh_ (ok : Resident outside res pre post xs y u M)
    {i} (hi : i∈fork.fork.lowerCache.rows) : i∈M.keys := by
  rw [ok.patch.keys]
  apply res.result.heap.live
  rw [res.issued.same]
  exact fork.lower_live hi

theorem Second.carry (snd : Second outside ok b U V W P Q L R z zs) :
    (model res.issued outside).Next W := by
  let q := model res.issued outside
  have other : root≠q.dir := by
    intro eq
    have ptr : FingerTree.Code.read M q.dir 3=some (.ptr q.l) := ok.next.roots.leftHeader
    have same := (ok.toChild outside).symm.trans ((congrArg
      (fun i => FingerTree.Code.read M i 3) eq).trans ptr)
    have addr := Word.ptr.inj (Option.some.inj same)
    have before : FingerTree.Code.read M q.l 2=some (.ptr q.dir) := ok.next.directory.parent false
    have hit := (congrArg (fun i => FingerTree.Code.read M i 2) addr).trans before
    rw [ok.patch.count] at hit;cases hit
  have ne := Patch.private_count ok.next ok.above.count other
  apply snd.body.ready ok.next
  intro i hi
  have low : i∈fork.fork.lowerCache.rows := lower_rows q hi
  refine ⟨ok.fresh_ outside low,?_⟩
  intro mem
  rw [Upper.footprint,←snd.active,←snd.private_] at mem
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_cons.mp left with eq|hit
    · exact ne (eq ▸ hi)
    exact fork.fork.cacheApart (List.mem_append_left _ low)
      (by rw [List.map_append];exact List.mem_append_right _ hit)
  apply fork.fork.cacheSeparate low
  rcases List.mem_cons.mp right with eq|hit
  · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
  exact List.mem_append_left _ (List.mem_append_right _
    (by rw [addresses,List.map_append];exact List.mem_append_left _ hit))

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
