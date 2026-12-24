module

public import DCH.Merger.Machine.ScanPivotNativeSuspend
import Mathlib.Tactic

/-! Scalar coordinate pairs survive the receiving, registration and splice instructions, even inside the caller’s directory. -/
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


namespace ArenaEdit

theorem separated {root : ℕ} (ok : Base h c) (src : Thread h root xs) :
    c.base∉root::xs.map Cell.addr := by
  intro mem
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp ((List.mem_cons.mp mem).resolve_left (base_not_header ok src))
  exact base_not_shell ok (Chain.hasPayload src.cells hq) eq.symm

theorem coordinates (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (dis : Disjoint st.model.next.left.toFinset st.model.next.right.toFinset)
    (ok : Base a.heap c) : Base v.heap c := by
  have reg : Base u.heap c := by
    obtain ⟨row,rd,hx,hy⟩ := ok
    have live : c.base∈a.heap.keys := Finmap.mem_of_lookup_eq_some rd
    have outside := outside_packet (data:=st.model.input) live
    have apart := untouched_handle (data:=st.model.input) live (fun q h _ eq => by
      rw [unshared st dis _ h] at eq;contradiction)
    have same (f : Fin 9) (hf : f=0 ∨ f=1) : FingerTree.Code.read u.heap c.base f=some (row f) :=
      st.model.run.fields _ _ _ outside apart (.inr (by omega))
        (Extends.read st.model.input.ext (by simp [FingerTree.Code.read,rd]))
    obtain ⟨t,lk,hd⟩ := fetch (same 0 (.inl rfl))
    exact ⟨_,lk,hd.trans hx,(show t 1=row 1 by
      simpa [FingerTree.Code.read,lk] using same 1 (.inr rfl)).trans hy⟩
  have thread_ : Thread u.heap (headers l r d) (pre++old::post) := by
    rw [←st.model.split];exact st.reg.thread d
  have away : c.base∉localAddrs (headers l r d) pre post xs := by
    have off := separated reg thread_
    have skip := outside_packet (data:=st.model.input) (i:=c.base)
      (Finmap.mem_of_lookup_eq_some ok.choose_spec.1)
    simp only [localAddrs,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at off ⊢
    tauto
  exact base_copy reg (fun f hf => st.splice.field _ f (.inl away)
    (.inr (by omega)) (.inr (by omega)))

theorem base_fields (before : Base h c) (after : Base k c) (f : Fin 9) (hf : f=0 ∨ f=1) :
    FingerTree.Code.read k c.base f=FingerTree.Code.read h c.base f := by
  obtain ⟨_,rd,x,y⟩ := before
  obtain ⟨_,rd',x',y'⟩ := after
  rcases hf with rfl|rfl <;> simp [FingerTree.Code.read,rd,rd',x,y,x',y']

end ArenaEdit

end DCH.JoinDelete.Physical.ForkPath.Borrowed
