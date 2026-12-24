module

public import DCH.Hull.ChartSlotArgs
public import DCH.Hull.ChartSlotWireJoin
import Mathlib.Tactic

/-! Two genuine merger creations in the six-field chart. The old
address directory and all old logical records survive. Both cache
certificates refer to the native trace simulated by this same run. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame JoinDelete.Physical Kinetic
open Merger.Physical (Extends)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {d : JoinDelete.Physical.Directory} {a b : BlockState.Store rep} {w v : Word}
  {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}

def fork : Routine 18 6 := .seq 0 ((clears args).code 0) (program Wire.twoLevels)

theorem fork_detail (hs : Merger.Spec ops rep φ C) (s : Host 16)
    (heap : s.heap=m ∪ frame) (away : m.Disjoint frame) (release : Release m (s.reg head))
    (packed_ : Packed H m mate) (closed : Closed H)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d H a.lines w) (u : Root d H b.lines v)
    (lhs : s.reg (reg 12)=w) (rhs : s.reg (reg 15)=v) :
    let z := (BlockState.primary hs).join a b
    ∃t k K next,fork.Runs s t (948*z.time) (s.size+6*z.time) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (t.reg head) ∧
      m.keys⊆k.keys ∧ Kept H m mate K k next ∧ Packed K k next ∧ Closed K ∧ Extends H K ∧
      Present z.ret ∧ Nonempty (Root d K z.ret.lines (t.reg (reg 13))) ∧
      ∃J g child leaf root,Embeds g ∅ J K ∧ (∀i∈H.keys,g i=i) ∧
        Nonempty (Wire.Wired H J d a.lines b.lines q.cells u.cells q.node u.node child leaf root) ∧
        t.reg (reg 13)=.ptr (g root) ∧ t.reg (reg 12)=.ptr (g child) ∧
        t.reg (reg 15)=.ptr (g leaf) := by
  obtain ⟨x,clean,held,spine,l,r,opened⟩ := args_runs s closed q u lhs rhs
  let y : Raw 16 := ⟨x.reg ∘ reg,H⟩
  obtain ⟨out,child,leaf,root,call,joined,ext,top,low,empty_,present,⟨result⟩⟩ :=
    q.join_runs hs y left right dis u l r
  have view : View y.heap y.reg x m frame mate :=
    ⟨held.trans heap,away,spine.symm ▸ release,packed_,fun _ => rfl⟩
  obtain ⟨t,k,g,K,next,go,rec_⟩ := translated Wire.growing_two call opened view
  have size : x.size=s.size := congrArg Finset.card (congrArg Finmap.keys held)
  have bound := (present_join hs left right dis).2
  have base := common q u (f:=g) rec_.held
  have moved : Nonempty (Root d K ((BlockState.primary hs).join a b).ret.lines
      (t.reg (reg 13))) := by
    rw [rec_.heap.ports 13,row_apply]
    refine ⟨renamed_root result rec_.image ?_⟩
    rw [show ((BlockState.primary hs).join a b).ret.lines=a.lines∪b.lines from
      (BlockState.primary hs).join_set a b dis]
    exact base
  refine ⟨t,k,K,next,(Routine.seq_runs 0 clean go).mono (by omega) (by omega),
    rec_.heap.union,rec_.heap.disjoint,rec_.heap.release,rec_.old,rec_.retains,rec_.heap.heap,
    rec_.closed,retained rec_.image ext closed rec_.held,present,moved,
    out.heap,g,child,leaf,root,rec_.image,rec_.held,joined,?_,?_,?_⟩
  · rw [rec_.heap.ports 13,row_apply,top];rfl
  · rw [rec_.heap.ports 12,row_apply,low];rfl
  · rw [rec_.heap.ports 15,row_apply,empty_];rfl

theorem fork_runs (hs : Merger.Spec ops rep φ C) (s : Host 16)
    (heap : s.heap=m ∪ frame) (away : m.Disjoint frame) (release : Release m (s.reg head))
    (packed_ : Packed H m mate) (closed : Closed H)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d H a.lines w) (u : Root d H b.lines v)
    (lhs : s.reg (reg 12)=w) (rhs : s.reg (reg 15)=v) :
    let z := (BlockState.primary hs).join a b
    ∃t k K next,fork.Runs s t (948*z.time) (s.size+6*z.time) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (t.reg head) ∧
      m.keys⊆k.keys ∧ Packed K k next ∧ Closed K ∧ Extends H K ∧
      Present z.ret ∧ Nonempty (Root d K z.ret.lines (t.reg (reg 13))) ∧
      ∃J g child leaf root,Embeds g ∅ J K ∧
        Nonempty (Wire.Wired H J d a.lines b.lines q.cells u.cells q.node u.node child leaf root) ∧
        t.reg (reg 13)=.ptr (g root) ∧ t.reg (reg 12)=.ptr (g child) ∧
        t.reg (reg 15)=.ptr (g leaf) := by
  obtain ⟨t,k,K,next,run,union,sep,rel,sub,_,pk,cl,ext,live,out,J,g,c,e,r,emb,_,wired,v₁,v₂,v₃⟩ :=
    fork_detail hs s heap away release packed_ closed left right dis q u lhs rhs
  exact ⟨t,k,K,next,run,union,sep,rel,sub,pk,cl,ext,live,out,J,g,c,e,r,emb,wired,v₁,v₂,v₃⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
