module

public import DCH.Merger.Machine.ScanPivotNativeMark
import Mathlib.Tactic

/-! Verify incoming predecessors locally on the modified interval. Elsewhere the unchanged old links suffice by bridge locality. -/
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

namespace Mark

def Correct (h : Storage) (J : Inputs) (loc : Point → ℕ) (q : Point) :=
  ∃val,FingerTree.Code.read h (loc q) 5=some (Publish.encode loc val) ∧
    ∀x,val=some x ↔ Adjacent (upperVertices J.points) x q ∧ x∉J.side (chooseSide J q)

theorem correct_cut {q : Point} (cut : J.visible=left++q::right)
    (set_ : FingerTree.Code.read h (loc q) 5=some (Publish.encode loc (mixed J left.getLast? q))) :
    Correct h J loc q :=
  ⟨_,set_,fun x => by rw [mixed_iff,prev_iff cut]⟩

theorem at_guard (cut : J.visible=left++right)
    (wrote : ∀q∈right.head?,FingerTree.Code.read h (loc q) 5=some (Publish.encode loc (mixed J left.getLast? q))) :
    ∀q∈right.head?,Correct h J loc q := by
  cases right with
  | nil => simp
  | cons q qs =>
    intro x hx
    obtain rfl := Option.some.inj (show some q=some x from hx)
    exact correct_cut cut (wrote _ rfl)

theorem final_wiring (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (size : m.heap.keys=w.heap.keys) (guards : ∀j : Fin 10,j∈[0,4,5,9] → m.regs j=w.regs j)
    (frame : ∀i f,f≠5 ∨ i∉(editedEnds I target_ right).map loc →
      FingerTree.Code.read m.heap i f=FingerTree.Code.read w.heap i f)
    (fixed : ∀q∈editedEnds I target_ right,Correct m.heap target_ loc q) :
    Repaired w m target_ loc := by
  have sub (q : Point) (hq : q∈editedEnds I target_ right) : q∈(target_).visible := by
    rcases List.mem_append.mp hq with body|last
    · exact (List.mem_filter.mp body).1
    · exact snap.now ▸ List.mem_append_right _ (List.mem_of_mem_head? (Option.mem_toList.mp last))
  refine ⟨size,guards,?_,?_⟩
  · intro i f safe
    exact frame _ _ (safe.imp_right fun no hit => no (List.map_subset _ sub hit))
  intro q vis
  by_cases edit : q∈editedEnds I target_ right
  · exact fixed _ edit
  have off : loc q∉(editedEnds I target_ right).map loc := by
    intro hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    have st := snap.staged
    exact edit (st.unique _ (st.mem_visible (sub _ hx)) _ (st.mem_visible vis) eq ▸ hx)
  have old : q∈I.visible := by
    by_contra hidden
    exact edit (List.mem_append_left _ (List.mem_filter.mpr ⟨vis,by simp [hidden]⟩))
  obtain ⟨b,link,geom⟩ := retained_incoming legal missing snap.old dis snap.incoming vis edit
  exact ⟨b,(frame _ _ (.inr off)).trans ((snap.keep _ old vis 5 (.inr (.inl rfl))).trans link),geom⟩

theorem narrow_invariant {prev next : Option Point} {s t : Local}
    (act : Wrote s t I loc prev next) (inc : Membership s.heap I loc) :
    Membership t.heap I loc := by
  intro q hq g
  obtain ⟨b,rd,ok⟩ := inc q hq g
  exact ⟨b,(act.frame _ _ (.inl (by cases g <;> decide))).trans rd,ok⟩

end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
