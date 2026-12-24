module

public import DCH.Merger.Machine.ScanPivotNativePortLocal
import Mathlib.Tactic

/-! Trace the packet and initial source lists the labelled merger actually uses. The first four shells are rim records. The induction consumes a link for every source base read. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

theorem field_zero (rows : Chain h 1 xs) : ∀x∈xs,FingerTree.Code.read h x.addr 0=some (.ptr x.base) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨row,lk,field,_,_,tail⟩ := rows
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · simp [FingerTree.Code.read,lk,field]
    exact ih tail _ mem

def paperPacket (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (d : Bool)
    (L : List Point) : TimeM ℕ (List ℕ) := do
  let coded ← Labelled.load c.code d L
  let packet ← Metered.marshal (interface (sourceEntry d))
    (sourceState v₀.core.raw.store.source.heap d) (fun _ => none) coded.2
  scan packet.state.heap 0 packet.head L

theorem packet_spec (shift : Shift c v₀ out.state I d p L) :
    (paperPacket c v₀ d L).ret=L.map (source c out.state d) ∧
    (paperPacket c v₀ d L).time≤47*L.length+6 := by
  let h := v₀.core.raw.store.source.heap
  let packet := L.map (c.code.cell ∅ d)
  obtain ⟨xs,chain,first,points,ids⟩ := Labelled.loaded h d packet
  have size : xs.length=L.length := by
    have len := congrArg List.length points
    simpa [packet] using len
  have bases : xs.map Cell.base=L.map (source c out.state d) := by
    have same : xs.map Cell.base=xs.map (out.state.core.raw.base d ∘ Cell.point) := by
      apply List.map_congr_left
      intro e me
      exact (shift.2 _ _ (show (e.point,e.base)∈marshalling h d packet (fun _ => none) from
        ids ▸ List.mem_map_of_mem me)).symm
    rw [same,←List.map_map,points]
    simp only [packet,List.map_map];rfl
  have run := scan_spec (ys:=[]) (by rw [List.append_nil];exact chain) size (field_zero chain)
  rw [List.append_nil,first,bases] at run
  have meter := Metered.marshal_spec (interface (sourceEntry d)) (sourceState h d)
    (fun _ => none) packet
  have coded : (Labelled.load c.code d L).ret.2=packet := by
    rw [(Labelled.load_spec ..).1];rfl
  dsimp only [h] at meter run
  simp only [paperPacket,TimeM.ret_bind,TimeM.time_bind,coded,(Labelled.load_spec ..).2,
    meter.1,run.1,run.2]
  have len : packet.length=L.length := List.length_map _
  exact ⟨trivial,by omega⟩

def paperSource (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (d : Bool)
    (L : List Point) : TimeM ℕ (List ℕ) := do
  let b := v₀.core.raw
  let hop := Labelled.step b.store.source.heap
  TimeM.tick 20
  scan b.store.source.heap 0 (hop (hop (hop (hop (hop (Labelled.threadHead b d)))))) L

theorem paper_source (state : Tagged c v₀ I name) (d : Bool) :
    (paperSource c v₀ d (I.side d)).ret=(I.side d).map (source c v₀ d) ∧
    (paperSource c v₀ d (I.side d)).time=14*(I.side d).length+22 := by
  obtain ⟨_,_,st,_⟩ := state
  let b := v₀.core.raw
  have input : b.inputs=code_ := st.ready.1
  have main := Switch.sources (show b.store.model.Valid from st.ready.2.1).bridge
  have th := (Switch.source_thread main.primary d).1
  obtain ⟨_,valid⟩ := main.primary.ready
  let cells_ := (Switch.layout b.store.model.source).source d
  have list_ : cells_.map Cell.point=(c.inner.pad b.inputs).side d := main.primary.points d
  obtain ⟨_,_,t₁,shape⟩ := Labelled.first_rows c.inner b.inputs d
  obtain ⟨_,_,t₂,cut⟩ := Labelled.first_rows c.outer I d
  rw [shape,input,c.code.side,cut,List.map_cons,List.map_cons,List.map_append,List.cons_append,List.cons_append,List.append_assoc] at list_
  obtain ⟨a,u,eq,_,e⟩ := List.map_eq_cons_iff.mp list_
  obtain ⟨y,u₁,h₁,_,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨z,u₂,h₂,_,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨t,u₃,h₃,_,e⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨xs,ys,pieces,rows,_⟩ := List.map_eq_append_iff.mp e
  rw [h₁,h₂,h₃,pieces] at eq
  change Thread _ _ cells_ at th
  have bases : xs.map Cell.base=(I.side d).map (source c v₀ d) := by
    have ids : xs.map Cell.base=xs.map (b.base d ∘ Cell.point) := by
      apply List.map_congr_left
      intro e me
      have mem : e∈cells_ := by rw [eq];exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ me))))
      exact (valid.base_id (d:=d) mem).symm
    rw [ids,←List.map_map,rows,List.map_map]
    rfl
  rw [eq] at th
  let hop := Labelled.step b.store.source.heap
  have visit : hop (hop (hop (Labelled.threadHead b d)))=.ptr z.addr := Labelled.advance th
  have link₁ : hop (.ptr z.addr)=.ptr t.addr := Labelled.step_eq th.forward.2.2.2.1
  have link₂ : hop (.ptr t.addr)=head (xs++ys) := by
    refine Labelled.step_eq ?_
    exact th.forward.2.2.2.2.1.trans (by cases xs++ys <;> rfl)
  have chain : Chain b.store.source.heap 1 (xs++ys) := th.cells.tail.tail.tail.tail
  have size : xs.length=(I.side d).length := by simpa using congrArg List.length bases
  have go := scan_spec chain size (fun _ h => field_zero chain _ (List.mem_append_left _ h))
  rw [bases] at go
  dsimp only [hop,b] at visit link₁ link₂ go
  simp only [paperSource,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,visit,link₁,link₂,go.1,go.2]
  exact ⟨trivial,by omega⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
