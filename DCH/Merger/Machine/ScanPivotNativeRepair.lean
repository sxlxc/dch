module

public import DCH.Merger.Machine.ScanPivotNativeSnapshot
import Mathlib.Tactic

/-! A precise bridge write schedule suffices to restore the post-update predecessor oracle. All other fields and the entire caller frame stay in place. -/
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

structure Repaired (s t : Memory) (J : Inputs) (loc : Point → ℕ) : Prop where
  size : t.heap.keys=s.heap.keys
  guards : ∀j : Fin 10,j∈[0,4,5,9] → t.regs j=s.regs j
  frame : ∀i f,f≠5 ∨ i∉J.visible.map loc →
    FingerTree.Code.read t.heap i f=FingerTree.Code.read s.heap i f
  installed : Incoming t.heap J loc

theorem window_frame (h : Storage) (loc : Point → ℕ) {right : List Point}
    (cut : J.visible=left++arc++right) (edges : List (Point×Point))
    (installed : ∀e∈edges,Needed I J right e) :
    ∀i f,f≠5 ∨ i∉J.visible.map loc →
      FingerTree.Code.read (installSparse h loc right edges) i f=FingerTree.Code.read h i f := by
  intro i f safe
  have outside (m : f=5) (q : Point) (hq : q∈J.visible) : i≠loc q := fun eq =>
    safe.resolve_left (fun ne => ne m) (eq ▸ List.mem_map_of_mem hq)
  refine Eq.trans (edit_frame _ _ _ ?_) (Edit.read_same _ _ _ _ ?_)
  · intro ed he
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp he
    by_cases eq : f=5
    · have endpoint := (installed e mem).2.1.2.1
      exact .inl (fun hit => outside eq _ (mem_upperChain.mpr endpoint) (Option.mem_some_iff.mp hit).symm)
    · exact .inr eq
  · by_cases eq : f=5
    · left
      intro hit
      obtain ⟨q,hq,at_⟩ := Option.mem_map.mp hit
      exact outside eq q (cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)) at_.symm
    · exact .inr eq

theorem repaired (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    {edges : List (Point×Point)} (schedule : ∀e,e∈edges ↔ Needed I target_ right e)
    (heap : m.heap=installSparse w.heap loc right edges)
    (regs : ∀j : Fin 10,j∈[0,4,5,9] → m.regs j=w.regs j) :
    Repaired w m target_ loc := by
  have st := snap.staged
  have inj : Set.InjOn loc (upperVertices (target_).points) := fun _ hq _ ht =>
    st.unique _ (st.mem_visible (mem_upperChain.mpr hq)) _ (st.mem_visible (mem_upperChain.mpr ht))
  have live (q) (hq : q∈(target_).visible) : loc q∈w.heap.keys := by
    obtain ⟨_,va⟩ := (st.refs _ (st.mem_visible hq)).1
    exact Retained.read_live va.primary
  refine ⟨by simp [heap,installSparse,resetGuard],regs,?_,?_⟩
  · rw [heap]
    exact window_frame w.heap loc snap.now edges (fun e h => (schedule _).mp h)
  · rw [heap]
    refine sparse_incoming legal missing snap.old dis h w.heap loc snap.incoming inj live ?_ ?_ edges schedule
    · intro q hq off
      have old : q∈I.visible := by
        by_contra new_
        exact off (List.mem_append_left _ (List.mem_filter.mpr ⟨hq,by simp [new_]⟩))
      exact snap.keep q old hq _ (.inr (.inl rfl))
    · intro q hq
      obtain ⟨vis,hidden⟩ := List.mem_filter.mp hq
      exact snap.blank q (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)

theorem Repaired.stage (repair : Repaired w m J loc) (src : Staged w J dir l r A B loc L) :
    Staged m J dir l r A B loc L := by
  have frame : PaperReplace.SourceFrame w.heap m.heap dir l r A B loc := by
    have ok (i : ℕ) (f : Fin 9) (safe : f≠5) (x : Word) (rd : FingerTree.Code.read w.heap i f=some x) :=
      (repair.frame _ _ (.inl safe)).trans rd
    constructor <;> intro i _ f hf <;> apply ok <;> fin_cases f <;> first | decide | simp at hf
  have state := frame.staged src
  exact ⟨state.legal,⟨(repair.guards 9 (by decide)).trans state.roots.current,state.roots.leftHeader,
    state.roots.rightHeader,state.roots.leftSource,state.roots.rightSource⟩,state.directory,
    state.left,state.right,state.shells,state.reserved,state.unique,state.separate,state.privateHeaders,
    state.refs,state.survivors⟩

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
