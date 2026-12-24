module

public import DCH.Hull.ChartSlotSoloPatchCall
import Mathlib.Tactic

/-! The charged publication only updates the parent's horizontal chain, its count and the caller-owned output. The old directory and private merger rows keep all their observations. -/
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

namespace Patch
open Merger.Physical.SharedHandle.Creation (Ready markWord)
open Merger.Physical.SharedHandle.Retained (read_live payload_old)
variable {regs : FingerTree.Code.Registers} {I : Merger.Inputs}
  {dir l r node : ℕ} {pre post xs A B : List Cell} {es : List Item}

theorem private_count (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I dir l r A B es)
    (count : FingerTree.Code.read H node 2=some (.scalar n))
    (off : node≠dir) : node∉[dir,l,r]++addresses A B++es.map Item.addr := by
  have not_ptr (i) (eq : FingerTree.Code.read H node 2=some (.ptr i)) : False := by
    rw [count] at eq; cases eq
  have shell {d : Bool} (v : Cell) (mem : v∈if d then B else A) (eq : v.addr=node) : False := by
    obtain ⟨e,he,h,_⟩ := old.members mem
    exact not_ptr e.addr (eq ▸ (old.refs e he).2.1 d v h)
  intro hit
  simp only [List.mem_append] at hit
  rcases hit with (hdr|src)|handle
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with eq|rfl|rfl
    · exact off eq
    · exact not_ptr _ (old.directory.parent false)
    · exact not_ptr _ (old.directory.parent true)
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp src
    exact (List.mem_append.mp hx).elim (fun h => shell (d:=false) x h eq)
      (fun h => shell (d:=true) x h eq)
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp handle
    have m := (old.refs e he).2.2.2
    change FingerTree.Code.read H e.addr 2=some _ at m
    rw [eq,count,markWord] at m;split at m <;> cases m

theorem Installed.base (upd : Installed H K node pre post xs x)
    (src : Thread H node (pre++x::post)) (chain : Merger.Physical.Chain H 1 xs)
    (base : Merger.Physical.Base H y) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read K y.base f=FingerTree.Code.read H y.base f := by
  obtain ⟨row,rd,xx,yy⟩ := base
  have different {cells : List Cell} (cells_ : Merger.Physical.Chain H 1 cells)
      (hit : y.base∈cells.map Cell.addr) : False := by
    obtain ⟨z,hz,addr⟩ := List.mem_map.mp hit
    have h := (Merger.Physical.SourceSplice.Chain.hasPayload cells_ hz).1
    rw [addr,FingerTree.Code.read,rd,Option.map_some,xx] at h;cases h
  have ne : y.base≠node := by
    intro eq
    have hd := Wire.thread_head src
    rw [Wire.word,←eq,FingerTree.Code.read,rd,Option.map_some,yy] at hd
    cases pre <;> cases hd
  exact fun f _ => upd.away y.base (fun h => (List.mem_cons.mp h).elim ne (different src.cells))
    (different chain) f

theorem Installed.source (upd : Installed H K node pre post xs x)
    (data : Counted H node (pre++x::post)) (chain : Merger.Physical.Chain H 1 xs)
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I dir l r A B es) (off : node≠dir)
    (apart : ([dir,l,r]++addresses A B++es.map Item.addr).Disjoint
      ((pre++x::post).map Cell.addr++xs.map Cell.addr)) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨regs,K⟩ I dir l r A B es := by
  have no := private_count old data.count off
  refine Wire.ready_read (m:=⟨regs,H⟩) old ?_ (fun c hc =>
    upd.base data.chain chain (payload_old old hc).2)
  intro i hi f _ _ _
  exact upd.away _ (fun mem => (List.mem_cons.mp mem).elim (fun eq => no (eq ▸ hi))
    (fun h => apart hi (List.mem_append_left _ h))) (fun h => apart hi (List.mem_append_right _ h)) f

end Patch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
