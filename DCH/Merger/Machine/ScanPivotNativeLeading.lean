module

public import DCH.Merger.Machine.ScanPivotNativeAcross
import Mathlib.Tactic

/-! The newly inserted prefix has a single source. Its head was marked by the first boundary write and its interior stays blank. Later search and bridge writes touch only records strictly to its right. -/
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

namespace Crossing
variable {packet : List Point} {g : Bool}

theorem leading_correct (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (write : Started w m J loc left packet) (cut : J.visible=left++packet++right)
    (blank : ∀q∈packet,FingerTree.Code.read w.heap (loc q) 5=some .nil)
    (one : ∀q∈packet,q∈J.side g) : ∀q∈packet,Mark.Correct m.heap J loc q := by
  intro q hq
  have vis x (hx : x∈packet) : x∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ hx)
  by_cases first : packet.head?=some q
  · obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp first
    have pos : J.visible=left++q::(rest++right) := by simp [cut,eq]
    exact Mark.correct_cut pos (write.first _ first)
  have off : loc q∉packet.head?.map loc := by
    intro hit
    obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
    exact first (st.unique _ (st.mem_visible (vis _ (List.mem_of_mem_head? hx)))
      _ (st.mem_visible (vis _ hq)) id ▸ hx)
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hq
  have nonempty : pre≠[] := by rintro rfl;exact first (by simp [eq])
  have pos : J.visible=(left++pre)++q::(post++right) := by simp [cut,eq]
  have no : mixed J (left++pre).getLast? q=none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨last,absent⟩ := (mixed_iff J _ _ x).mp hx
    rw [Tangent.same_side dis (one _ hq)] at absent
    rw [List.getLast?_append_of_ne_nil _ nonempty] at last
    exact absent (one _ (eq ▸ List.mem_append_left _ (List.mem_of_getLast? last)))
  apply Mark.correct_cut pos
  rw [no]
  exact (write.frame _ _ (.inr off)).trans (blank _ hq)

theorem apart (st : Staged w J dir l r A B loc L)
    (cut : J.visible=left++packet++right) {q x : Point} (a : q∈packet) (b : x∈right) :
    loc q≠loc x := by
  have av : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ a)
  have bv : x∈J.visible := cut ▸ List.mem_append_right _ b
  have nd : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [cut] at nd
  intro eq
  exact (List.nodup_append'.mp nd).2.2 (List.mem_append_right _ a)
    (st.unique _ (st.mem_visible av) _ (st.mem_visible bv) eq ▸ b)

theorem both_correct (st : Staged w J dir l r A B loc I.visible) (dis : exclusive J)
    (write : Started w m J loc left L) (cut : J.visible=(left++L)++(arc++right))
    (bound : Mark.Linked m n J loc (left++L) arc right)
    (blank : ∀q∈L++arc,FingerTree.Code.read w.heap (loc q) 5=some .nil)
    (first : ∀q∈L,q∈J.side d) (one : ∀q∈arc,q∈J.side g) :
    ∀q∈(L++arc)++right.head?.toList,Mark.Correct n.heap J loc q := by
  have same := retarget (m:=m) st (write.guards 9 (by decide)) (fun _ _ ne => write.frame _ _ (.inl ne))
  have split : J.visible=(left++L)++arc++right := by simpa using cut
  intro q hq
  rcases List.mem_append.mp hq with body|last
  · rcases List.mem_append.mp body with lo|hi
    · obtain ⟨value,read,geom⟩ := leading_correct st dis write cut
        (fun _ h => blank _ (List.mem_append_left _ h)) first _ lo
      refine ⟨value,Eq.trans (bound.frame _ _ (.inr ⟨?_,?_⟩)) read,geom⟩
      · intro hit
        obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
        exact apart st cut lo (List.mem_append_left _ (List.mem_of_mem_head? hx)) id.symm
      · intro hit
        obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
        exact apart st cut lo (List.mem_append_right _ (List.mem_of_mem_head? hx)) id.symm
    · refine Mark.inside same dis bound split ?_ g one q hi
      intro x hx
      refine (write.frame _ _ (.inr ?_)).trans (blank _ (List.mem_append_right _ hx))
      intro hit
      obtain ⟨z,hz,id⟩ := Option.mem_map.mp hit
      exact apart st cut (List.mem_of_mem_head? hz) (List.mem_append_left _ hx) id
  · exact Mark.at_guard split bound.last _ (Option.mem_toList.mp last)

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
