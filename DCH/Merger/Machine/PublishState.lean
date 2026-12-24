module

public import DCH.Merger.Machine.RemovalSplice
import Mathlib.Tactic

/-! Publication converts records still carrying historical visibility
into a complete indexed state for the new hull, emitting only vertices
that were absent from the old boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def HistoricalRef (h : Storage) (dir : ℕ) (seen : List Point) (loc : Point → ℕ) (A B : List Cell) (p : Point) : Prop :=
  (∃ b, Valid h (loc p) p b (occurrences A B p)) ∧ Backlinks h (loc p) (occurrences A B p) ∧
    FingerTree.Code.read h (loc p) 8=some (.ptr dir) ∧
    FingerTree.Code.read h (loc p) 2=some (if p∈seen then Word.ptr (loc p) else .nil)

structure Staged (m : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (loc : Point → ℕ) (seen : List Point) : Prop where
  legal : I.Legal
  roots : HullRefresh.Roots m dir l r A B
  directory : Directory m.heap dir (headers l r)
  left : A.map Cell.point=I.left
  right : B.map Cell.point=I.right
  shells : (addresses A B).Nodup
  reserved : Reserved dir l r A B
  unique : ∀ p∈(A++B).map Cell.point, ∀ q∈(A++B).map Cell.point,loc p=loc q → p=q
  separate : ∀ p∈(A++B).map Cell.point, loc p∉addresses A B
  privateHeaders : ∀ p∈(A++B).map Cell.point, loc p≠l ∧ loc p≠r ∧ loc p≠dir
  refs : ∀ p∈(A++B).map Cell.point, HistoricalRef m.heap dir seen loc A B p
  survivors : ∀ p∈(A++B).map Cell.point, p∈seen → p∈I.visible

variable {m : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {loc : Point → ℕ} {seen : List Point}
variable (state : Staged m I dir l r A B loc seen)
include state

theorem Staged.mem_visible {p : Point} (hp : p∈I.visible) : p∈(A++B).map Cell.point := by
  obtain ⟨t,mem⟩ := Retained.visible_owned I hp
  cases t with
  | false => rw [List.map_append]; exact List.mem_append_left _ (state.left ▸ mem)
  | true => rw [List.map_append]; exact List.mem_append_right _ (state.right ▸ mem)

theorem Staged.member {z : Cell} (hz : z∈A++B) : ∃ t,(occurrences A B z.point).atSide t=some z := by
  have ord (t : Bool) : Increasing (cells t A B) := by
    have val : (cells t A B).map Cell.point=I.side t := by cases t <;> first | exact state.left | exact state.right
    have h := (BaseChain.of_canonical (state.legal.side_canonical t)).increasing
    rw [←val] at h
    exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp h
  rcases List.mem_append.mp hz with h|h
  · exact ⟨false,partner_eq (ord false) h⟩
  · exact ⟨true,partner_eq (ord true) h⟩

theorem Staged.stable : HullRefresh.StableRows m.heap dir seen loc (A++B) := by
  refine ⟨?_,?_,fun q hq x hx => state.unique _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hx)⟩
  · intro row h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,bl,par,mark⟩ := state.refs _ (List.mem_map_of_mem hv)
    obtain ⟨t,occ⟩ := state.member hv
    exact ⟨bl t v occ,par,by simpa [VisibleFlags.row,VisibleFlags.word] using mark⟩
  · intro id hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact state.separate _ (List.mem_map_of_mem (f:=Cell.point) hq)

theorem Staged.restored {n : Memory} (root : n.regs 9=.ptr dir) (post : HullRefresh.Restored m.heap n.heap dir loc seen I l r A B) :
    Indexed n I dir l r A B loc := by
  have small (i : ℕ) (f : Fin 9) (safe : f≠2 ∧ f≠5 ∧ f≠6 ∧ f≠7) :=
    post.unchanged i f safe.2.1 safe.2.2.1 safe.2.2.2 (.inl safe.1)
  have dir' : Directory n.heap dir (headers l r) := ⟨fun d => (small _ _ (by cases d <;> decide)).trans (state.directory.header d),fun t => by
    have keep : headers l r t∉I.visible.map loc := by
      rintro h;obtain ⟨q,hq,id⟩ := List.mem_map.mp h
      have sep := state.privateHeaders q (state.mem_visible hq)
      cases t <;> first | exact sep.1 id | exact sep.2.1 id
    exact (post.unchanged _ 2 (by decide) (by decide) (by decide) (.inr keep)).trans (state.directory.parent t)⟩
  refine ⟨state.legal,⟨root,dir'.header false,dir'.header true,post.leftSource,post.rightSource⟩,dir',
    state.left,state.right,state.shells,state.reserved,state.unique,state.separate,state.privateHeaders,?_⟩
  intro p hp
  obtain ⟨⟨b,v⟩,back,parent,mark⟩ := state.refs p hp
  refine ⟨⟨b,⟨⟨(small _ 0 (by decide)).trans v.primary,fun t => (small _ _ (by cases t <;> decide)).trans (v.shell t)⟩,
    v.owned,hasRows_copy v.rows (fun _ _ _ => small _ 0 (by decide)) (fun _ _ _ f hf => small _ f (by rcases hf with rfl|rfl <;> decide))⟩⟩,
    ?_,(small _ 8 (by decide)).trans parent,?_⟩
  · intro t z at_
    have h := at_
    rw [occurrence_side] at h
    have mem := Retained.side_in (List.mem_of_find?_eq_some h)
    have keep : z.addr∉I.visible.map loc := by
      rintro h;obtain ⟨q,hq,id⟩ := List.mem_map.mp h
      exact state.separate _ (state.mem_visible hq) (id ▸ List.mem_map_of_mem (f:=Cell.addr) mem)
    exact (post.unchanged _ 2 (by decide) (by decide) (by decide) (.inr keep)).trans (back t z at_)
  · by_cases vis : p∈I.visible
    · simpa [vis] using post.reported p vis
    · have keep : loc p∉I.visible.map loc := by
        rintro h;obtain ⟨q,hq,id⟩ := List.mem_map.mp h
        exact vis (state.unique q (state.mem_visible hq) p hp id ▸ hq)
      have notSeen : p∉seen := fun h => vis (state.survivors p hp h)
      simpa [vis,notSeen] using (post.unchanged _ 2 (by decide) (by decide) (by decide) (.inr keep)).trans mark

theorem Staged.publish (zero : m.regs 2=.nil) :
    ∃ res : CallResult finishProgram.machine.State, finishProgram.evaluates ⟨finishStart,m.regs,m.heap⟩ res ∧
      res.output=(I.visible.filter (fun p => decide (p∉seen))).map loc ∧
      Indexed (Native.memory res.state) I dir l r A B loc ∧ res.state.heap.keys=m.heap.keys ∧
      (∀ i,FingerTree.Code.read res.state.heap i 0=FingerTree.Code.read m.heap i 0) ∧
      res.time≤60*(A.length+B.length)+18*I.visible.length+40 ∧ res.peak≤m.heap.keys.card+res.output.length := by
  obtain ⟨res,ev,out,root,post,time,peak⟩ := finish_scan m seen loc state.roots zero state.stable I state.legal state.left state.right state.shells
  exact ⟨res,ev,out,state.restored (n:=Native.memory res.state) root post,post.size,fun i => post.unchanged i 0 (by decide) (by decide) (by decide) (.inl (by decide)),time,peak⟩

end DCH.Merger.Physical.TwoSource
