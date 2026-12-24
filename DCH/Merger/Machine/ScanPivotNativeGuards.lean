module

public import DCH.Merger.Machine.ScanPivotNativeRetire
import Mathlib.Tactic

/-! Recover the two old source guards via the retired shell and both public links via the retired locator, even when the old occurrence had an empty side. Preserve the caller base during retirement. -/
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

theorem Saved.neighbors (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w) :
    w.regs 7=ptr (lastAddr pre) ∧ w.regs 8=ptr (headAddr post) := by
  have old_ : Thread u.heap (headers l r d) (pre++old::post) := by
    rw [←st.model.split]
    exact st.reg.thread _
  have unique := old_.unique
  simp only [List.map_append,List.map_cons,List.nodup_cons,List.nodup_append] at unique
  have away := packet_apart st.model.input st.model.split
  have skip : old.addr∉xs.map Cell.addr :=
    fun mem => away mem (by simp)
  have out : old.addr∉localAddrs (headers l r d) pre post xs := by
    simp only [localAddrs,List.map_append,List.mem_cons,List.mem_append]
    rintro (eq|((left|right)|fresh))
    · exact unique.1 (by simp [eq])
    · exact unique.2.2.2 _ left _ List.mem_cons_self rfl
    · exact unique.2.2.1.1 right
    · exact skip fresh
  obtain ⟨before,after⟩ := old_.neighbors
  rw [←st.splice.field _ _ (.inl out) (.inl skip) (.inr (by decide))] at before after
  exact ⟨Option.some.inj (ret.previous.symm.trans before),Option.some.inj (ret.next.symm.trans after)⟩

theorem Saved.public (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w) :
    FingerTree.Code.read a.heap (pivot) 1=some (w.regs 4) ∧
    FingerTree.Code.read a.heap (pivot) 6=some (w.regs 5) := by
  have src := st.model.input.ready
  have mem := Retained.side_in st.was
  have hit := List.mem_map_of_mem (f:=Cell.point) mem
  have live := Retained.read_live (src.indexed.refs _ hit).2.2.1
  have skip := outside_packet (data:=st.model.input) live
  have neq := src.indexed.privateHeaders _ hit
  have off := src.indexed.separate _ hit
  have out : (pivot)∉localAddrs (headers l r d) pre post xs := by
    simp only [localAddrs,List.map_append,List.mem_cons,List.mem_append]
    have a0 (x : ℕ) (m : x∈(pre++old::post).map Cell.addr) : (pivot)≠x := by
      rw [←st.model.split] at m
      obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
      exact fun e => off (e ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in h))
    rintro (eq|((left|right)|fresh))
    · cases d <;> first | exact neq.1 eq | exact neq.2.1 eq
    · exact a0 _ (by simp [left]) rfl
    · exact a0 _ (by simp [right]) rfl
    · exact skip fresh
  have same (f : Fin 9) (notSide : f≠SharedHandle.side d) (notTwo : f≠2) (notFive : f≠5) :
      FingerTree.Code.read v.heap (pivot) f=FingerTree.Code.read a.heap (pivot) f := by
    rw [st.splice.field _ _ (.inl out) (.inl skip) (.inr notFive)]
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    have old_ : FingerTree.Code.read a.heap (pivot) f=some (row f) := by simp [FingerTree.Code.read,lk]
    exact (st.model.run.auxiliary _ _ _ skip neq.2.2 notSide notTwo
      (Extends.read st.model.input.ext old_)).trans old_.symm
  exact ⟨(same _ (by cases d <;> decide) (by decide) (by decide)).symm.trans ret.left,
    (same _ (by cases d <;> decide) (by decide) (by decide)).symm.trans ret.right⟩

theorem retire (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (away : old.point∉I.side (!d))
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) :
    ∃w,(release d).Runs v w 10 v.heap.keys.card ∧ Saved v old (pivot) w ∧
      Staged w st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  have none_ : Retained.opposite d A B old=none := by
    unfold Retained.opposite Partners.partner
    cases h : List.find? _ _ with
    | none => rfl
    | some y =>
      have mem : y∈cells (!d) A B := List.mem_of_find?_eq_some h
      have pt := of_decide_eq_true (List.find?_some (p:=fun q : Cell => decide (q.point=old.point)) h)
      have opp := st.model.input.ready.side_points (!d) ▸ List.mem_map_of_mem (f:=Cell.point) mem
      rw [pt] at opp
      exact (away opp).elim
  obtain ⟨_,fields⟩ := st.field_old
  rw [none_] at fields
  have mem := Retained.side_in st.was
  have sep : (pivot)≠old.addr := fun e =>
    st.model.input.ready.indexed.separate _ (List.mem_map_of_mem (f:=Cell.point) mem)
      (e ▸ List.mem_map_of_mem (f:=Cell.addr) mem)
  obtain ⟨w,run,ret⟩ := release_runs d fields st.splice.handle (st.original mem) sep
  have ext : Extends n.heap w.heap := by
    rw [st.heap,none_,ret.erased]
    exact kept_more _ _ _ _
  have stored := (st.staged privacy).extends ext
  have root := ret.dir.trans (st.splice.directory.trans st.model.run.directory)
  exact ⟨w,run,ret,stored.legal,⟨root,stored.roots.leftHeader,stored.roots.rightHeader,
    stored.roots.leftSource,stored.roots.rightSource⟩,stored.directory,stored.left,stored.right,stored.shells,
    stored.reserved,stored.unique,stored.separate,stored.privateHeaders,stored.refs,stored.survivors⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed
