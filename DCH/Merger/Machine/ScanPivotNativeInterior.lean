module

public import DCH.Merger.Machine.ScanPivotNativeEnds
import Mathlib.Tactic

/-! Only the two boundary bridges can change when the newly visible run is on one source. Every internal incoming slot remains blank. -/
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

structure Linked (s t : Memory) (J : Inputs) (loc : Point → ℕ) (left arc right : List Point) : Prop where
  size : t.heap.keys=s.heap.keys
  guards : ∀j : Fin 10,j∈[0,4,5,9] → t.regs j=s.regs j
  frame : ∀i f,f≠5 ∨ (i∉arc.head?.map loc ∧ i∉right.head?.map loc) →
    FingerTree.Code.read t.heap i f=FingerTree.Code.read s.heap i f
  first : ∀q∈arc.head?,FingerTree.Code.read t.heap (loc q) 5=some (Publish.encode loc (mixed J left.getLast? q))
  last : ∀q∈right.head?,FingerTree.Code.read t.heap (loc q) 5=some (Publish.encode loc (mixed J (left++arc).getLast? q))

theorem inside (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (linked : Linked w m J loc left arc right) (cut : J.visible=left++arc++right)
    (blank : ∀q∈arc,FingerTree.Code.read w.heap (loc q) 5=some .nil)
    (g : Bool) (side_ : ∀q∈arc,q∈J.side g) :
    ∀q∈arc,Correct m.heap J loc q := by
  intro q hq
  have current : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ hq)
  have nd : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [cut] at nd
  have front (x : Point) (hx : x∈arc.head?) : x∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? hx))
  have rear (x : Point) (hx : x∈right.head?) : x∈J.visible :=
    cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hx)
  by_cases first : arc.head?=some q
  · obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp first
    have pos : J.visible=left++q::(rest++right) := by simp [cut,eq]
    exact correct_cut pos (linked.first q first)
  have stale : FingerTree.Code.read m.heap (loc q) 5=some .nil := by
    refine (linked.frame _ _ (.inr ⟨?_,?_⟩)).trans (blank q hq)
    · intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      exact first (st.unique _ (st.mem_visible (front x hx)) _ (st.mem_visible current) id ▸ hx)
    · intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      exact (List.nodup_append'.mp nd).2.2 (List.mem_append_right _ hq)
        (st.unique _ (st.mem_visible (rear x hx)) _ (st.mem_visible current) id ▸ List.mem_of_mem_head? hx)
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hq
  have nonempty : pre≠[] := by rintro rfl;exact first (by simp [eq])
  have pos : J.visible=(left++pre)++q::(post++right) := by simp [cut,eq]
  have from_ : chooseSide J q=g := by
    have hit := side_ _ hq
    cases g with
    | false => simp [chooseSide,show q∈J.left from hit]
    | true =>
      have off : q∉J.left := fun mem =>
        Finset.disjoint_left.mp dis (List.mem_toFinset.mpr mem) (List.mem_toFinset.mpr hit)
      simp [chooseSide,off]
  have no : mixed J (left++pre).getLast? q=none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨last,absent⟩ := (mixed_iff J _ _ x).mp hx
    rw [from_] at absent
    rw [List.getLast?_append_of_ne_nil _ nonempty] at last
    exact absent (side_ x (eq ▸ List.mem_append_left _ (List.mem_of_getLast? last)))
  apply correct_cut pos
  rw [no];exact stale

theorem completed (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (g : Bool) (onSide : ∀q∈fresh_,q∈(target_).side g)
    (linked : Linked w m target_ loc left fresh_ right) : Repaired w m target_ loc := by
  refine final_wiring snap legal missing dis linked.size linked.guards ?_ ?_
  · intro i f safe
    refine linked.frame _ _ (safe.imp_right fun off => ⟨?_,?_⟩)
    · intro hit
      obtain ⟨x,hx,eq⟩ := Option.mem_map.mp hit
      exact off (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_of_mem_head? hx),eq⟩)
    · intro hit
      obtain ⟨x,hx,eq⟩ := Option.mem_map.mp hit
      exact off (List.mem_map.mpr ⟨_,List.mem_append_right _ (Option.mem_toList.mpr hx),eq⟩)
  intro q hq
  rcases List.mem_append.mp hq with mid|last
  · refine inside snap.staged dis linked snap.now ?_ g onSide q mid
    intro x hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank x (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)
  · exact at_guard snap.now linked.last q (Option.mem_toList.mp last)

end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
