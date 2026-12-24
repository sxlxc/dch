module

public import DCH.Merger.Machine.RemovalKeys
public import DCH.Merger.Machine.RemovalMemory
import Mathlib.Tactic

/-! Every surviving heap key on the public two-source removal path is
a source shell, caller base, union locator, or directory/header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register RemovalModel
open scoped Classical

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
local notation "Ctx" => RemovalModel.Context d s m u I dir l r A B es pre old post xs ids pkt

theorem RemovalModel.Context.keepCell (c : Ctx) {z : Cell} (mem : z∈A++B) (ne : z≠old) : z∈c.A'++c.B' := by
  have kept {b : Bool} (x : z∈cells b A B) : z∈cells b c.A' c.B' := by
    rw [c.cellSide];by_cases eq : b=d
    · subst b;rw [c.changed];rw [c.split] at x
      rcases List.mem_append.mp x with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ ((List.mem_cons.mp h).resolve_left ne)
    · exact c.kept x (.inl eq)
  rcases List.mem_append.mp mem with lft|rgt
  · exact Retained.side_in (kept (b:=false) lft)
  · exact Retained.side_in (kept (b:=true) rgt)

theorem RemovalModel.Context.otherLives (c : Ctx) {y : Cell} (op : Retained.opposite d A B old=some y) :
    y∈c.A'++c.B' ∧ y.point=old.point := by
  have h : y∈cells (!d) A B := List.mem_of_find?_eq_some op
  exact ⟨Retained.side_in (c.cellSide (!d) ▸ c.unchanged ▸ h),of_decide_eq_true (List.find?_some (p:=fun q : Cell => decide (q.point=old.point)) op)⟩

theorem RemovalModel.Context.freshIn (c : Ctx) {q : Cell} (inc : q∈xs) : q∈c.A'++c.B' :=
  Retained.side_in (c.cellSide d ▸ c.inserted inc)

variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.retained_key {i : ℕ} (hi : i∈n.heap.keys) :
    i∈u.heap.keys ∧ i≠old.addr ∧
    (i=old.base → ∃ y,Retained.opposite d A B old=some y ∧ y.base=i) ∧
    (i=locate es old.point → ∃ y,Retained.opposite d A B old=some y) := by
  rw [st.heap,Retire.kept_keys,st.splice.keys] at hi
  cases op : Retained.opposite d A B old with
  | none =>
    simp only [op,Finset.mem_erase] at hi
    exact ⟨hi.2.2.2,hi.2.2.1,fun eq => (hi.2.1 eq).elim,fun eq => (hi.1 eq).elim⟩
  | some y =>
    by_cases shared : old.base=y.base
    · simp only [op,shared,ite_true,Finset.mem_erase] at hi
      exact ⟨hi.2,hi.1,fun eq => ⟨y,rfl,shared.symm.trans eq.symm⟩,fun _ => ⟨y,rfl⟩⟩
    · simp only [op,shared,ite_false,Finset.mem_erase] at hi
      exact ⟨hi.2.2,hi.2.1,fun eq => (hi.1 eq).elim,fun _ => ⟨y,rfl⟩⟩

/-- The result table may be any ghost table recovered from the indexed
post-publication state, provided it names the registered handles. -/
theorem Transition.covered {out : Memory} {fs : List Item}
    (closed : Covered s.heap dir l r A B es)
    (packet : ∀i∈m.heap.keys,i∈s.heap.keys ∨ i∈xs.map Cell.addr ∨ i∈xs.map Cell.base)
    (keyEq : out.heap.keys=n.heap.keys) (ready : Ready out st.model.next dir l r st.model.A' st.model.B' fs)
    (agree : ∀ p∈(st.model.A'++st.model.B').map Cell.point,locate fs p=st.model.loc p) :
    Covered out.heap dir l r st.model.A' st.model.B' fs := by
  let c := st.model
  have handle {p} (mem : p∈(c.A'++c.B').map Cell.point) : c.loc p∈fs.map Item.addr := by
    obtain ⟨e,he,_,id⟩ := ready.item mem
    exact id.trans (agree p mem) ▸ List.mem_map_of_mem (f:=Item.addr) he
  intro i finalMem
  have h := st.retained_key (keyEq ▸ finalMem)
  have keepShell {q : Cell} (mult : q∈A++B) (eq : q.addr=i) : i∈addresses c.A' c.B' := by
    have stay : q≠old := fun same => h.2.1 (eq ▸ same ▸ rfl)
    exact eq ▸ List.mem_map_of_mem (f:=Cell.addr) (c.keepCell mult stay)
  have keepBase {q : Cell} (mem : q∈A++B) (eq : q.base=i) : i∈(c.A'++c.B').map Cell.base := by
    by_cases go : q=old
    · subst q;obtain ⟨y,op,ey⟩ := h.2.2.1 eq.symm
      exact ey ▸ List.mem_map_of_mem (f:=Cell.base) (c.otherLives op).1
    · exact eq ▸ List.mem_map_of_mem (f:=Cell.base) (c.keepCell mem go)
  have keepHandle {e : Item} (he : e∈es) (eq : e.addr=i) : i∈fs.map Item.addr := by
    let p := e.group.primary.point
    have orig := c.input.ready.primary_in he
    have oldKey : locate es p=i := (locate_mem c.input.ready.points he).trans eq
    have stable := c.loc_old (List.mem_map_of_mem (f:=Cell.point) orig)
    have new_ : p∈(c.A'++c.B').map Cell.point := by
      by_cases removed : p=old.point
      · obtain ⟨y,op⟩ := h.2.2.2 (removed ▸ oldKey.symm)
        obtain ⟨mem,ep⟩ := c.otherLives op
        exact ep.trans removed.symm ▸ List.mem_map_of_mem (f:=Cell.point) mem
      · exact List.mem_map_of_mem (f:=Cell.point) (c.keepCell orig (fun e => removed (congrArg Cell.point e)))
    exact stable.trans oldKey ▸ handle new_
  have cover : i∈[dir,l,r] ∨ i∈addresses c.A' c.B' ∨ i∈(c.A'++c.B').map Cell.base ∨ i∈fs.map Item.addr := by
    have was := h.1
    rw [c.keys] at was
    rcases Finset.mem_union.mp was with start|new_
    · rcases packet i start with starting|shell|base
      · have before := List.mem_toFinset.mp (closed starting)
        simp only [footprint,List.mem_cons,List.mem_append] at before
        rcases before with x|x|x|(sh|bs)|hd
        · exact .inl (by simp [x])
        · exact .inl (by simp [x])
        · exact .inl (by simp [x])
        · obtain ⟨q,hq,eq⟩ := List.mem_map.mp sh;exact .inr (.inl (keepShell hq eq))
        · obtain ⟨q,hq,eq⟩ := List.mem_map.mp bs;exact .inr (.inr (.inl (keepBase hq eq)))
        · obtain ⟨e,he,eq⟩ := List.mem_map.mp hd;exact .inr (.inr (.inr (keepHandle he eq)))
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp shell
        exact .inr (.inl (List.mem_map_of_mem (f:=Cell.addr) (c.freshIn hq)))
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp base
        exact .inr (.inr (.inl (List.mem_map_of_mem (f:=Cell.base) (c.freshIn hq))))
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new_)
      have input := (List.mem_filter.mp hq).1
      exact .inr (.inr (.inr ((c.loc_new input).trans eq ▸ handle (List.mem_map_of_mem (f:=Cell.point) (c.freshIn input)))))
  apply List.mem_toFinset.mpr
  simpa only [footprint,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,or_assoc] using cover

end DCH.Merger.Physical.TwoSource
