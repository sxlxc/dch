module

public import DCH.Merger.Machine.RemovalIndices
public import DCH.Merger.Machine.RetirementFrame
public import DCH.Merger.Machine.PublishState
import Mathlib.Tactic

/-! The residual heap supports a complete scan of both updated chains.
Its payloads are real input records, including any shared caller base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

structure Transition (d : Bool) (s m u v n : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (pre : List Cell) (old : Cell) (post xs : List Cell) (ids : Cell→ℕ) (pkt : List (Point×ℕ)) : Prop where
  model : RemovalModel.Context d s m u I dir l r A B es pre old post xs ids pkt
  splice : Spliced u v d (headers l r d) (locate es old.point) old pre post xs
  heap : n.heap=Retire.kept v.heap d (locate es old.point) old (Retained.opposite d A B old)
  root : n.regs 9=.ptr dir
  clear : n.regs 2=.nil

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.reg : @Registered s m u I dir l r A B es d old.point (xs.map Cell.point) xs pkt st.model.input ids :=
  ⟨st.model.run,st.model.gone⟩

theorem Transition.was : old∈cells d A B := st.model.split ▸ List.mem_append_right _ List.mem_cons_self

theorem Transition.original {z : Cell} (hz : z∈A++B) : HasPayload v.heap z := by
  have h := Retained.payload_old st.model.input.ready hz
  have patch := (Retained.extend_patch st.model.input.ext).trans st.model.run.patch
  exact st.splice.payload _ ⟨patch.payload _ _ _ (.inl rfl) h.1,patch.base h.2⟩

theorem Transition.field_old : ∃ b,Fields v.heap (locate es old.point) b (owners d old (Retained.opposite d A B old)) := by
  obtain ⟨b,hand⟩ := st.reg.source st.was rfl
  have va := (st.model.input.ready.indexed.refs _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was))).2.2.1
  have fresh := outside_packet (data:=st.model.input) (Retained.read_live va)
  exact ⟨b,⟨(st.splice.field _ 0 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans hand.primary,fun t =>
    (st.splice.field _ _ (.inr (by cases t <;> decide)) (.inl fresh) (.inr (by cases t <;> decide))).trans (hand.shell t)⟩⟩

theorem Transition.prior {z : Cell} (hz : z∈st.model.A'++st.model.B') : HasPayload v.heap z := by
  rcases st.model.new_or_old hz with fresh|old_
  · exact st.splice.payload _ (Chain.hasPayload (st.model.run.patch.chain st.model.input.chain) fresh)
  · exact st.original old_

theorem Transition.point_old {z : Cell} (hz : z∈st.model.A'++st.model.B') (pt : z.point=old.point) :
    Retained.opposite d A B old=some z := by
  obtain ⟨t,mem⟩ : ∃ t,z∈st.model.chain t := (List.mem_append.mp hz).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have diff : t≠d := fun eq => st.model.removed_absent (pt ▸ List.mem_map_of_mem (f:=Cell.point) (eq ▸ mem))
  have op : t=(!d) := by cases t <;> cases d <;> simp_all
  have orig : z∈cells (!d) A B := st.model.unchanged ▸ (op ▸ mem)
  unfold Retained.opposite;rw [←pt];exact partner_eq (st.model.input.ready.order _) orig

theorem Transition.cell_away {z : Cell} (hz : z∈st.model.A'++st.model.B') :
    z.addr≠old.addr ∧ z.addr≠locate es old.point := by
  have oldData := st.original (Retained.side_in st.was)
  have pay := st.prior hz
  have sh : z.addr≠old.addr := fun eq => Retained.other_apart st.model.input.ready st.was (st.point_old hz (shell_same pay oldData eq)) eq
  refine ⟨sh,?_⟩
  rcases st.model.new_or_old hz with fresh|unchanged
  · have flag := (st.model.input.ready.indexed.refs _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was))).2.2.1
    exact fun eq => st.model.input.fresh _ (List.mem_map_of_mem (f:=Cell.addr) fresh) (eq.symm ▸ Retained.read_live flag)
  · exact fun eq => st.model.input.ready.indexed.separate _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was))
      (eq ▸ List.mem_map_of_mem (f:=Cell.addr) unchanged)

theorem Transition.after {z : Cell} (hz : z∈st.model.A'++st.model.B') : HasPayload n.heap z := by
  have pay := st.prior hz
  have oldPay := st.original (Retained.side_in st.was)
  obtain ⟨b,fields⟩ := st.field_old
  obtain ⟨sh,hand⟩ := st.cell_away hz
  rw [st.heap]
  refine ⟨(Retire.read_kept _ _ _ _ _ _ _ sh (.inl (base_not_shell oldPay.2 pay).symm) (.inl hand)).trans pay.1,
    base_copy pay.2 (fun f _ => Retire.read_kept _ _ _ _ _ _ f (base_not_shell pay.2 oldPay) ?_ (.inl (Retire.base_away fields pay.2)))⟩
  by_cases eq : z.base=old.base
  · exact .inr (by simp [st.point_old hz (base_same pay.2 oldPay.2 eq),eq])
  · exact .inl eq

theorem Transition.header_away {i : ℕ} (hi : i∈[dir,l,r]) :
    i≠old.addr ∧ i≠old.base ∧ i≠locate es old.point := by
  have reserve := st.model.input.ready.reserved hi
  have prior := Retained.side_in st.was
  have sep := st.model.input.ready.indexed.privateHeaders _ (List.mem_map_of_mem (f:=Cell.point) prior)
  refine ⟨fun eq => reserve (List.mem_append_left _ (eq ▸ List.mem_map_of_mem (f:=Cell.addr) prior)),
    fun eq => reserve (List.mem_append_right _ (eq ▸ List.mem_map_of_mem (f:=Cell.base) prior)),?_⟩
  rcases (show i=dir ∨ i=l ∨ i=r by simpa using hi) with rfl|rfl|rfl <;> tauto

theorem Transition.retained_header {i : ℕ} (hi : i∈[dir,l,r]) (f : Fin 9) :
    FingerTree.Code.read n.heap i f=FingerTree.Code.read v.heap i f := by
  obtain ⟨sh,base,id⟩ := st.header_away hi
  rw [st.heap];exact Retire.read_kept _ _ _ _ _ _ _ sh (.inl base) (.inl id)

theorem Transition.thread (t : Bool) : Thread n.heap (headers l r t) (st.model.chain t) := by
  have prior : Thread v.heap (headers l r t) (st.model.chain t) := by
    by_cases eq : t=d
    · subst t;simpa [RemovalModel.Context.chain,RemovalModel.chain] using st.splice.source
    · have op : t=(!d) := by cases t <;> cases d <;> simp_all
      subst t;simpa [RemovalModel.Context.chain,RemovalModel.chain] using
        st.splice.thread (st.reg.thread (!d)) (opposite_apart st.model.input st.model.split)
  have all_ {z : Cell} (hz : z∈st.model.chain t) : z∈st.model.A'++st.model.B' := Retained.side_in (st.model.cellSide t ▸ hz)
  have kept (i : ℕ) (hi : i∈headers l r t::(st.model.chain t).map Cell.addr) (f : Fin 9) :
      FingerTree.Code.read n.heap i f=FingerTree.Code.read v.heap i f := by
    rcases List.mem_cons.mp hi with rfl|hz
    · exact st.retained_header (by cases t <;> simp [headers]) f
    · obtain ⟨z,memz,rfl⟩ := List.mem_map.mp hz
      have h := all_ memz
      obtain ⟨sh,id⟩ := st.cell_away h
      rw [st.heap]
      exact Retire.read_kept _ _ _ _ _ _ f sh (.inl (base_not_shell (st.original (Retained.side_in st.was)).2 (st.prior h)).symm) (.inl id)
  have links := prior.forward.copy (fun i h => kept i h 1)
  exact ⟨links,prior.backward.copy (fun i h => kept i (by simpa only [List.mem_cons,List.mem_reverse] using h) 8),prior.unique,
    build_chain _ links.2 (fun _ hz => st.after (all_ hz))⟩

theorem Transition.directory : Directory n.heap dir (headers l r) := by
  have header (t : Bool) : FingerTree.Code.read v.heap dir (side t)=some (.ptr (headers l r t)) :=
    (st.splice.field _ _ (.inr (by cases t <;> decide)) (.inl (outside_packet (data:=st.model.input)
      (Retained.root_live st.model.input.ready (by simp)))) (.inr (by cases t <;> decide))).trans (st.reg.directory.header t)
  refine ⟨fun t => (st.retained_header (by simp) _).trans (header t),fun t => ?_⟩
  exact (st.retained_header (by cases t <;> simp [headers]) _).trans ((st.splice.field _ 2 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans (st.reg.directory.parent t))

end DCH.Merger.Physical.TwoSource
