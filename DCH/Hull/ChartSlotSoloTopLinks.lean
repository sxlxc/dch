module

public import DCH.Hull.ChartSlotSoloTopLower
import Mathlib.Tactic

/-! The upper survivors retain their locators and original vertical edges. Their children still belong to the current lower chain. -/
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

structure Reach (H : Rows 9) (d : JoinDelete.Physical.Directory)
    (node : ℕ) (es : List Item) (below : List Cell) (v : Cell) : Prop where
  base : v.base=d.base v.point
  parent : FingerTree.Code.read H v.addr 2=some (.ptr node)
  handle : FingerTree.Code.read H v.addr 3=some (.ptr (locate es v.point))
  down : ∃c∈below,c.point=v.point ∧ FingerTree.Code.read H v.addr 5=some (.ptr c.addr)

def postTable (H : Rows 9) (L R : List Cell) (zs : List Upper.Promotion) :=
  (L++Upper.aside zs++R).map (Upper.item H)

theorem Resident.reaches (ok : Resident outside res pre post xs y u M)
    {v} (hv : v∈fork.fork.upper) (ne : v.point≠p) :
    Reach M d root fork.fork.upperCache.entries (pre++xs++post) v := by
  obtain ⟨owns,loc,_⟩ := ok.cover outside hv
  obtain ⟨side,_,w,hw,pt,link⟩ := (fork.high v hv).1
  cases side with
  | true => cases hw
  | false =>
    change w∈fork.fork.lower at hw
    rw [ok.split_] at hw
    have member : w∈pre++xs++post := by
      have off : w≠y := fun e => ne (pt.symm.trans ((congrArg Cell.point e).trans ok.old))
      simp only [List.mem_append,List.mem_cons] at hw ⊢
      tauto
    obtain ⟨_,sent⟩ := res.issued.old
    have mid := (sent.fixed (f:=5) (by decide)).trans link
    exact ⟨fork.fork.upperHull.handles _ hv,owns,loc,w,member,pt,
      (ok.patch.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans
        ((res.result.heap.same _ (read_live mid) _ (.inr (by decide)) (.inr (by decide))).trans mid)⟩

theorem Second.old (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p) {v} (hv : v∈P++Q) :
    Reach W d root (postTable W L R zs) (pre++xs++post) v := by
  have mem : v∈fork.fork.upper := by
    rw [snd.active];simp only [List.mem_append,List.mem_cons] at hv ⊢;tauto
  have vis : v.point∈(Upper.side (if side then S else T)).visible := by
    rw [Upper.visible,←(snd.order outside pt).2]
    apply List.mem_map_of_mem
    simp only [List.mem_append] at hv ⊢;tauto
  have ne : v.point≠p := by
    rw [Upper.visible] at vis
    exact fun eq => outside (eq ▸ upperVertices_subset _ (mem_upperChain.mp vis))
  obtain ⟨addr,top,loc,c,hc,eq,link⟩ := ok.reaches outside mem ne
  have before : v.point∈(Upper.side (S∪T)).visible := by
    rw [Upper.visible,←fork.fork.upperHull.points];exact List.mem_map_of_mem mem
  have actual : locate (postTable W L R zs) v.point=locate fork.fork.upperCache.entries v.point :=
    (snd.updated outside src pt).2.2 _ before vis
  have off : v.addr≠root := by
    intro same
    have h := (congrArg (fun i => FingerTree.Code.read M i 2) same.symm).trans top
    rw [ok.above.count] at h;cases h
  have same := snd.body.more (read_live top)
  exact ⟨addr,(same _ ⟨by decide,by decide,by decide,.inr off⟩).trans top,
    by rw [actual];exact (same _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans loc,
    c,hc,eq,(same _ ⟨by decide,by decide,by decide,.inl (by decide)⟩).trans link⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
