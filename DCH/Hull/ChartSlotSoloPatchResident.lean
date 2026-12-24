module

public import DCH.Hull.ChartSlotSoloPatchLevel
import Mathlib.Tactic

/-! After publication every lower occurrence reaches its stable point, current locator, parent and immediate child. This includes both survivors and the ordered output interval. -/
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
open Merger.Physical.SharedHandle.Retained (read_live)
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}

theorem Replaced.low (res : Replaced fork x p side outside J a G t)
    (src : Children H d S T l r A B) (hy : y∈fork.fork.lower) :
    Issued (model res.issued outside) d G child y := by
  have stable := fork.fork.lowerHull.handles _ hy
  obtain ⟨u,sent⟩ := res.issued.old
  have at_ := Wire.current fork.lowerLevel.level.cells (fun z hz => (fork.low z hz).2) hy
  have owns := (sent.keeps _ _ _ at_).level
  let q := model res.issued outside
  have private_ : y.addr∉q.es.map Item.addr := by
    intro hit
    apply fork.fork.cacheApart (List.mem_append_left _ (List.mem_append_right _ hit))
    rw [List.map_append];exact List.mem_append_left _ (List.mem_map_of_mem hy)
  have same {i f w} (rd : FingerTree.Code.read K i f=some w) (hf : f=0 ∨ f=3 ∨ f=5) :
      FingerTree.Code.read G i f=some w := by
    have mid := (sent.fixed hf).trans rd
    exact (res.result.heap.same _ (read_live mid) f (.inr (by omega)) (.inr (by omega))).trans mid
  refine ⟨stable,(res.result.heap.same _ (read_live owns) _ (.inr (by decide)) (.inl private_)).trans owns,
    same (fork.location_low hy).handleAt (by decide),?_⟩
  obtain ⟨dir,_,z,hz,pt,down⟩ := (fork.low y hy).1
  refine ⟨z.addr,same down (by decide),?_⟩
  have present : FingerTree.Code.read H z.addr 0=some (.ptr z.base) ∧ z.base=d.base z.point := by
    cases dir
    · exact ⟨(Merger.Physical.SourceSplice.Chain.hasPayload src.left.chain hz).1,src.left.handles z hz⟩
    · exact ⟨(Merger.Physical.SourceSplice.Chain.hasPayload src.right.chain hz).1,src.right.handles z hz⟩
  rw [stable,←pt,←present.2]
  exact same (Merger.Physical.SourceSplice.Extends.read fork.extends_ present.1) (by decide)

structure Resident (res : Replaced fork x p side outside J a G t)
    (pre post xs : List Cell) (y : Cell) (u : Descent.Machine) (M : Rows 9) : Prop where
  split_ : fork.fork.lower=pre++y::post
  old : y.point=p
  ordered : xs.map Cell.point=(model res.issued outside).revealed
  attached : Attached (model res.issued outside) J G child xs
  fresh : ∀z∈xs,z.addr∉J.keys
  patch : Patch.Installed G M child pre post xs y
  ports : Patch.Sent t u post xs
  body : JoinDelete.Physical.JoinVisibility.HullList d M (if side then S else T) (pre++xs++post)
  links : ∀v∈pre++xs++post,Issued (model res.issued outside) d M child v
  next : (model res.issued outside).Next M
  above : Counted M root fork.fork.upper
  top : AtTop fork M

theorem resident (res : Replaced fork x p side outside J a G t)
    (src : Children H d S T l r A B) (split_ : fork.fork.lower=pre++y::post)
    (point : y.point=p) (chain : Merger.Physical.Chain G 1 xs)
    (order : xs.map Cell.point=(model res.issued outside).revealed)
    (cells_ : ∀z∈xs,z.addr∉J.keys ∧ Issued (model res.issued outside) d G child z)
    (attached : Attached (model res.issued outside) J G child xs)
    (upd : Patch.Installed G M child pre post xs y) (ports : Patch.Sent t u post xs) :
    Resident outside res pre post xs y u M := by
  let q := model res.issued outside
  have fresh := fun z hz => (cells_ z hz).1
  have both := res.tables outside src split_ chain fresh upd
  have installed (v) (hv : v∈pre++xs++post) : Issued q d M child v := by
    have off : v.addr≠child := fun eq => (List.nodup_cons.mp upd.thread.unique).1
      (eq ▸ List.mem_map_of_mem hv)
    apply upd.vertical _ off
    by_cases new_ : v∈xs
    · exact (cells_ v new_).2
    apply res.low outside src
    rw [split_]
    simp only [List.mem_append,List.mem_cons] at hv ⊢
    tauto
  refine ⟨split_,point,order,attached,fresh,upd,ports,⟨upd.thread.cells,?_,fun v hv => (installed v hv).stable⟩,
    installed,both.1,res.top outside split_ chain fresh upd,both.2⟩
  have before : q.before=pre.map Cell.point++q.p::post.map Cell.point := by
    rw [prior,←fork.fork.lowerHull.points,split_,List.map_append,List.map_cons,point]
    rfl
  change _=q.after_
  rw [List.map_append,List.map_append,order,q.split before]

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
