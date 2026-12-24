module

public import DCH.Merger.Machine.CreateGate
public import DCH.Merger.Machine.SoloRepresentation
import Mathlib.Tactic

/-! Reusable two-source state after publication. A handle retains an
arbitrary currently owned caller base, both shell pointers, the permanent
directory, and its exact old-visibility mark. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

def basesOf (A B : List Cell) : Bases := fun d => SoloMachine.searchBase (if d then B else A)

def markWord (seen : List Point) (es : List Item) (p : Point) :=
  if p∈seen then Word.ptr (locate es p) else .nil

def footprint (dir l r : ℕ) (A B : List Cell) (es : List Item) :=
  dir::l::r::((A++B).map Cell.addr++(A++B).map Cell.base++es.map Item.addr)

def Covered (h : Storage) (dir l r : ℕ) (A B : List Cell) (es : List Item) :=
  h.keys⊆(footprint dir l r A B es).toFinset

structure Ready (m : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item) : Prop where
  legal : I.Legal
  roots : HullRefresh.Roots m dir l r A B
  directory : Directory m.heap dir (headers l r)
  left : A.map Cell.point=I.left
  right : B.map Cell.point=I.right
  shells : (addresses A B).Nodup
  handles : (es.map Item.addr).Nodup
  points : (es.map (fun e => e.group.primary.point)).Nodup
  side : ∀ d, es.filterMap (fun e => e.group.owners.atSide d)=if d then B else A
  refs : ∀ e∈es, (∃ base, Valid m.heap e.addr e.group.primary.point base e.group.owners) ∧
    Backlinks m.heap e.addr e.group.owners ∧ FingerTree.Code.read m.heap e.addr 8=some (.ptr dir) ∧
    FingerTree.Code.read m.heap e.addr 2=some (markWord I.visible es e.group.primary.point)
  reserved : Reserved dir l r A B
  separate : (es.map Item.addr).Disjoint (addresses A B)
  privateHeaders : ∀ e∈es, e.addr≠l ∧ e.addr≠r ∧ e.addr≠dir

theorem Prepared.published {m : Memory} {dir l r A B es} (prep : Prepared m dir l r A B es)
    (I : Inputs) (legal : I.Legal) (a : A.map Cell.point=I.left) (b : B.map Cell.point=I.right)
    (nd : (addresses A B).Nodup) (n : Memory) (root : n.regs 9=.ptr dir)
    (pub_ : HullRefresh.Restored m.heap n.heap dir (locate es) [] I l r A B) :
    Ready n I dir l r A B es := by
  obtain ⟨u,out,liveL,liveR,liveD,alive⟩ := prep.initial
  have apart : (es.map Item.addr).Disjoint (addresses A B) := by
    intro addr hi hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact out.fresh _ he (alive _ hq)
  have sourceMem {p : Point} (hp : p∈I.visible) : ∃ q∈A++B, q.point=p := by
    have src := upperVertices_subset _ (mem_upperChain.mp hp)
    change p∈I.left.toFinset ∪ I.right.toFinset at src
    rw [←a,←b] at src
    rcases Finset.mem_union.mp src with hl|hr
    · obtain ⟨q,hq,ep⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
      exact ⟨q,List.mem_append_left _ hq,ep⟩
    · obtain ⟨q,hq,ep⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact ⟨q,List.mem_append_right _ hq,ep⟩
  have locate_live {p : Point} (hp : p∈I.visible) : locate es p∈es.map Item.addr := by
    obtain ⟨q,hq,rfl⟩ := sourceMem hp
    obtain ⟨e,he,_,_,_,eq⟩ := out.member hq
    rw [eq]; exact List.mem_map_of_mem he
  have ids {v : ℕ} (inU : v∈u.heap.keys) : v∉I.visible.map (locate es) := by
    intro hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (locate_live hp)
    exact out.fresh _ he (eq ▸ inU)
  have maybe (d : Bool) : headers l r d∈u.heap.keys := by cases d <;> assumption
  have dir' : Directory n.heap dir (headers l r) := ⟨fun d => (pub_.unchanged _ _ (by cases d <;> decide)
    (by cases d <;> decide) (by cases d <;> decide) (.inl (by cases d <;> decide))).trans (prep.directory.header d),
    fun d => (pub_.unchanged _ 2 (by decide) (by decide) (by decide) (.inr (ids (maybe d)))).trans (prep.directory.parent d)⟩
  refine ⟨legal,⟨root,dir'.header false,dir'.header true,pub_.leftSource,pub_.rightSource⟩,dir',a,b,nd,out.handles,out.points,
    (fun d => by cases d <;> first | exact out.left | exact out.right),?_,prep.reserved,apart,?_⟩
  · intro e he
    obtain ⟨own,back,parent,mark⟩ := out.ok e he
    have small (i : ℕ) (f : Fin 9) (yes : f≠2 ∧ f≠5 ∧ f≠6 ∧ f≠7) :=
      pub_.unchanged i f yes.2.1 yes.2.2.1 yes.2.2.2 (.inl yes.1)
    have rows := hasRows_copy own.rows (fun _ _ _ => small _ 0 (by decide))
      (fun _ _ _ f hf => small _ f (by rcases hf with rfl|rfl <;> decide))
    refine ⟨⟨_,⟨⟨(small _ 0 (by decide)).trans own.primary,fun d => (small _ _ (by cases d <;> decide)).trans (own.shell d)⟩,
      own.owned,rows⟩⟩,?_,(small _ 8 (by decide)).trans parent,?_⟩
    · intro d q oc
      have pos : q∈(if d then B else A) := by
        cases d with
        | false => rw [←out.left]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩
        | true => rw [←out.right]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩
      have inSrc : q∈A++B := by cases d <;> first | exact List.mem_append_left _ pos | exact List.mem_append_right _ pos
      have free := ids (alive q.addr (List.mem_map_of_mem inSrc))
      exact (pub_.unchanged _ 2 (by decide) (by decide) (by decide) (.inr free)).trans (back d q oc)
    · have key := locate_mem out.points he
      by_cases shown : e.group.primary.point∈I.visible
      · simpa [markWord,shown,key] using pub_.reported _ shown
      · have away : e.addr ∉ I.visible.map (locate es) := by
          intro hit
          obtain ⟨p,hp,eq⟩ := List.mem_map.mp hit
          obtain ⟨v,hv,rfl⟩ := sourceMem hp
          obtain ⟨f,hf,_,_,vpt,vaddr⟩ := out.member hv
          have id := List.inj_on_of_nodup_map out.handles hf he (vaddr.symm.trans eq)
          exact shown (id ▸ vpt ▸ hp)
        simpa [markWord,shown] using (pub_.unchanged _ 2 (by decide) (by decide) (by decide) (.inr away)).trans mark
  · intro e he
    have fresh := out.fresh e he
    exact ⟨fun eq => fresh (eq ▸ liveL),fun eq => fresh (eq ▸ liveR),fun eq => fresh (eq ▸ liveD)⟩

end DCH.Merger.Physical.SharedHandle.Creation
