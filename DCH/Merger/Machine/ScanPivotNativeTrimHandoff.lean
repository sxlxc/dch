module

public import DCH.Merger.Machine.ScanPivotNativeTrimReserve
import Mathlib.Tactic

/-! The stronger handoff also preserves the seventh field of each live handle, permitting an independent search cache. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

theorem finish_reserve (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points)
    (repair : Repaired w m target_ loc) :
    ∃t,deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost (fresh_).length) (w.heap.keys.card+(fresh_).length) ∧
      Done D dir l r A B I target_ loc w t ∧
      (∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs → ∀i∈xs.map Cell.addr,i∉w.heap.keys) ∧
      ∀i v,FingerTree.Code.read w.heap i 7=some v → FingerTree.Code.read t.heap i 7=some v := by
  have saved (q) (mem : q∈left++right) (f : Fin 9) (hf : f=1 ∨ f=6) :
      FingerTree.Code.read m.heap (loc q) f=FingerTree.Code.read h (loc q) f := by
    have old : q∈I.visible := by rw [snap.old];simp at mem ⊢;tauto
    have cur : q∈(target_).visible := by rw [snap.now];simp at mem ⊢;tauto
    exact (repair.frame _ _ (.inl (by rcases hf with rfl|rfl <;> decide))).trans
      (snap.keep q old cur f (by tauto))
  obtain ⟨t,run,size,house,packet,ex,reserved⟩ := deliver_reserve (repair.stage snap.staged) snap.bases
    snap.now rfl snap.guards saved repair.installed ((repair.guards 0 (by decide)).trans snap.nil_)
    ((repair.guards 4 (by decide)).trans snap.lo) ((repair.guards 5 (by decide)).trans snap.hi)
  rw [repair.size] at run size reserved
  let store := stitched m.heap loc left fresh_ right
  have same (i : ℕ) (away : i∉(target_).visible.map loc) (f : Fin 9) :
      FingerTree.Code.read store i f=FingerTree.Code.read w.heap i f :=
    (outside_stitch _ _ snap.now i away f).trans (repair.frame _ _ (.inr away))
  have frame (i : ℕ) (live : i∈w.heap.keys) (off : i∉(target_).visible.map loc) : t.heap.lookup i=w.heap.lookup i := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    have field (f : Fin 9) : FingerTree.Code.read store i f=some (row f) := by
      rw [same i off];simp [FingerTree.Code.read,lk]
    obtain ⟨other,here,_⟩ := fetch (field 0)
    have eq : other=row := funext fun f => by simpa [FingerTree.Code.read,here] using field f
    rw [lk,←eq]
    exact ex _ _ here
  have clean : Clean t.heap target_ loc := by
    intro q hq hidden
    have ne : q≠p := by rintro rfl; exact missing hq
    have old : q∉I.visible := fun hv => hidden (legal.survivors hv ne)
    have names (y) (hy : y∈(target_).points) : y∈(A++B).map Cell.point := by
      rw [List.map_append,snap.staged.left,snap.staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp hy).imp List.mem_toFinset.mp List.mem_toFinset.mp)
    have off : loc q∉(target_).visible.map loc := by
      intro hit
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
      exact hidden (snap.staged.unique y (snap.staged.mem_visible hy) q (names _ hq) eq ▸ hy)
    exact Extends.read ex ((same _ off 5).trans (snap.blank q hq old))
  have kept7 (i v) (read_ : FingerTree.Code.read w.heap i 7=some v) :
      FingerTree.Code.read t.heap i 7=some v := by
    apply Extends.read ex
    rw [←repair.frame i 7 (.inl (by decide))] at read_
    exact (stitch_frame _ _ _ _ _ _ (by intro e;contradiction) (by intro e;contradiction)
      (by intro e;contradiction)).trans read_
  refine ⟨t,run,⟨size,⟨house,clean⟩,house.valid,?_,?_,frame⟩,reserved,kept7⟩
  · rw [List.map_map]
    exact List.map_congr_left fun q hq => house.valid q (List.mem_filter.mp hq).1
  · obtain ⟨retained,cells,resident,ext,first,chain,points,owns,fresh⟩ := packet.contents
    refine ⟨retained,cells,⟨resident,?_⟩,ext,first,chain,points,owns,fresh⟩
    intro q hq hidden
    obtain ⟨reg,index⟩ := resident.index
    have mem : q∈(A++B).map Cell.point := by
      rw [List.map_append,index.left,index.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
    obtain ⟨row,lk,_⟩ := fetch (index.refs _ mem).2.2.1
    have hit : retained.lookup (loc q)=some row := lk
    have actual := clean q hq hidden
    simpa [FingerTree.Code.read,hit,ext _ _ hit] using actual


end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
