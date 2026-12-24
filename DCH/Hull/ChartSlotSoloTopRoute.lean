module

public import DCH.Hull.ChartSlotSoloTopContact
import Mathlib.Tactic

/-! The first publication discharges every register, interval and live-handle premise of the upper traversal, including when its returned interval is empty. -/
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
theorem Resident.contact (ok : Resident outside res pre post xs y u M)
    (hx : x∈fork.fork.upper) (pt : x.point=p) :
    let c := fork.fork.upperCache
    ∃z∈c.a,z.point=p ∧ Upper.Site M y.addr root x.addr fork.fork.topDir c.l z.addr := by
  let c := fork.fork.upperCache
  have top := ok.top
  have mem : p∈(inputsAt false (S∪T) ∅).side false := by
    change p∈UpperChain (S∪T)
    rw [←pt,←fork.fork.upperHull.points];exact List.mem_map_of_mem hx
  obtain ⟨z,hz,point⟩ := top.find mem
  obtain ⟨e,he,oc,_,loc⟩ := top.members hz
  obtain ⟨b,valid⟩ := (top.refs e he).1
  have left := valid.shell false
  rw [oc] at left
  obtain ⟨_,_,back⟩ := ok.selected outside hx pt
  obtain ⟨level,name,root⟩ := ok.cover outside hx
  rw [pt,←point,loc] at name
  exact ⟨z,hz,point,back,level,root,top.roots.leftHeader,e.addr,name,left⟩

theorem Resident.top_issue (ok : Resident outside res pre post xs y u M)
    (hx : x∈fork.fork.upper) (pt : x.point=p) :
    let c := fork.fork.upperCache
    let s : Machine := ⟨fun i => u.reg (Fin.castAdd 21 i),M⟩
    ∃v zs,Upper.issue.Runs s v (54*xs.length+29) (s.size+3*xs.length) ∧
      Upper.Prepared M v.heap root fork.fork.topDir zs ∧ zs.map Upper.Promotion.child=xs ∧
      v.reg 0=Merger.Physical.head (Upper.above zs) ∧ v.reg 1=Merger.Physical.head (Upper.aside zs) ∧
      ∃z∈c.a,z.point=p ∧ Upper.Open v x.addr root z.addr fork.fork.topDir c.l := by
  obtain ⟨z,hz,point,site⟩ := ok.contact outside hx pt
  obtain ⟨arg,top,_⟩ := ok.selected outside hx pt
  let s : Machine := ⟨fun i => u.reg (Fin.castAdd 21 i),M⟩
  obtain ⟨v,zs,run,created,same,first,second,opened⟩ := Upper.issue_runs (s:=s)
    (Upper.interval ok.patch) site arg ok.ports.stop top
  exact ⟨v,zs,run,created,same,first,second,z,hz,point,opened⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
