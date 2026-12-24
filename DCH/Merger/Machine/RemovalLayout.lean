module

public import DCH.Merger.Machine.RemovalSplice
import Mathlib.Tactic

/-! The two source headers and the old/new shell lists are separated on
every public removal. The opposite source may share caller bases and
geometric points with the edited source. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem disjoint_sides {A B : List Cell} (nd : (addresses A B).Nodup) (d : Bool) :
    ((cells (!d) A B).map Cell.addr).Disjoint ((cells d A B).map Cell.addr) := by
  have sep := (List.nodup_append.mp (List.map_append ▸ (show ((A++B).map Cell.addr).Nodup from nd))).2.2
  cases d with
  | false => exact fun _ a b => sep _ b _ a rfl
  | true => exact fun _ a b => sep _ a _ b rfl

theorem header_unequal {s I dir l r A B es} (state : Ready s I dir l r A B es) {d old}
    (hm : old∈cells d A B) : headers l r (!d)≠headers l r d := by
  have thr (t : Bool) : Thread s.heap (headers l r t) (cells t A B) := by cases t <;> first | exact state.roots.leftSource | exact state.roots.rightSource
  intro same
  have source := (thr d).forward.1
  have opp := (thr (!d)).forward.1
  change FingerTree.Code.read s.heap _ 1=some (nextAt ((cells d A B).map Cell.addr) .nil) at source
  change FingerTree.Code.read s.heap _ 1=some (nextAt ((cells (!d) A B).map Cell.addr) .nil) at opp
  rw [same] at opp
  have he := Option.some.inj (opp.symm.trans source)
  have sep := disjoint_sides state.shells d
  cases xs : cells d A B with
  | nil => simp [xs] at hm
  | cons x xs =>
    cases ys : cells (!d) A B with
    | nil => simp [xs,ys,nextAt] at he
    | cons y ys =>
      have eq : y.addr=x.addr := by simpa [xs,ys,nextAt] using he
      rw [xs,ys] at sep
      exact sep (List.mem_cons_self (a:=y.addr)) (eq ▸ (List.mem_cons_self (a:=x.addr)))

theorem partition {s I dir l r A B es d p} (st : Ready s I dir l r A B es) (mem : p∈I.side d) :
    ∃ old pre post, old.point=p ∧ cells d A B=pre++old::post := by
  obtain ⟨old,hm,pt⟩ := st.find mem
  obtain ⟨pre,post,split⟩ := List.append_of_mem hm
  exact ⟨old,pre,post,pt,split⟩

variable {s m : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {p : Point} {L : List Point} {xs : List Cell} {pkt : List (Point × ℕ)}
variable (data : Native.OpenInput s m xs pkt I dir l r A B es d p L)
include data

theorem packet_apart {old pre post} (eq : cells d A B=pre++old::post) :
    (xs.map Cell.addr).Disjoint (headers l r d::(pre++old::post).map Cell.addr) := by
  intro i hi h
  apply data.fresh i hi
  rcases List.mem_cons.mp h with rfl|h
  · exact Retained.root_live data.ready (by cases d <;> simp [headers])
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact Retained.read_live (Retained.payload_old data.ready (Retained.side_in (eq.symm ▸ hq))).1

theorem opposite_apart {old pre post} (eq : cells d A B=pre++old::post) :
    (headers l r (!d)::(cells (!d) A B).map Cell.addr).Disjoint (localAddrs (headers l r d) pre post xs) := by
  have hm : old∈cells d A B := eq ▸ List.mem_append_right _ List.mem_cons_self
  have roots := header_unequal data.ready hm
  have member {z : Cell} (h : z∈pre++post) : z∈cells d A B := by
    rw [eq]; rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  have sep := disjoint_sides data.ready.shells d
  intro i hi out
  rcases List.mem_cons.mp out with eqRoot|cell
  · subst i; rcases List.mem_cons.mp hi with same|occ
    · exact roots same.symm
    · obtain ⟨v,hv,id⟩ := List.mem_map.mp occ
      exact data.ready.reserved (a:=headers l r d) (by cases d <;> simp [headers])
        (List.mem_append_left _ (id ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in hv)))
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp cell
    rcases List.mem_append.mp hz with oldCell|newCell
    · have source := member oldCell
      rcases List.mem_cons.mp hi with eq|oc
      · exact data.ready.reserved (a:=headers l r (!d)) (by cases d <;> simp [headers])
          (List.mem_append_left _ (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in source)))
      · exact sep oc (List.mem_map_of_mem (f:=Cell.addr) source)
    · apply data.fresh _ (List.mem_map_of_mem (f:=Cell.addr) newCell)
      rcases List.mem_cons.mp hi with eq|oc
      · exact eq ▸ Retained.root_live data.ready (by cases d <;> simp [headers])
      · obtain ⟨v,hv,id⟩ := List.mem_map.mp oc
        exact id ▸ Retained.read_live (Retained.payload_old data.ready (Retained.side_in hv)).1

end DCH.Merger.Physical.TwoSource
