module

public import DCH.Merger.Machine.CreatedLocators
public import DCH.Machine.Call
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Determinism transfers both resource bounds to the concrete evaluation
returned by the extractor. Its total peak includes the caller's old rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Handle
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}
  {m : Memory} {dir l r : ℕ} {A B : List Cell} {entries : List Item}

theorem elapsed (ready : Creation.Ready m I dir l r A B entries)
    (input : Memory) (reply : CallResult Creation.program.machine.State)
    (lhs : input.regs 0=head A) (rhs : input.regs 1=head B)
    (one : Chain input.heap 1 A) (two : Chain input.heap 1 B)
    (ran : Creation.program.evaluates ⟨Creation.createStart,input.regs,input.heap⟩ reply) :
    reply.time≤112*(I.left.length+I.right.length)+94 ∧
      reply.peak≤ input.heap.keys.card+2*(I.left.length+I.right.length)+3 := by
  obtain ⟨s,ev,dir',a₀,b₀,es,layout,out,time,peak,rest⟩ := Creation.run_framed_clean input I ready.legal
    A B lhs rhs one two ready.shells ready.left ready.right
  obtain ⟨_,t,_,tm,pk⟩ := ran
  obtain ⟨_,u,_,a,b⟩ := ev
  obtain ⟨_,steps,space⟩ := t.unique u
  rw [tm,pk,steps,space,←a,←b,←ready.left,←ready.right,List.length_map,List.length_map]
  exact ⟨time,peak⟩

theorem entry (ready : Creation.Ready m I dir l r A B entries) (vis : p∈I.visible) :
    ∃e∈entries,p=e.group.primary.point ∧ locate entries p=e.addr := by
  have src := upperVertices_subset _ (mem_upperChain.mp vis)
  have side_ : ∃ d,p∈I.side d := by
    change p∈I.left.toFinset∪I.right.toFinset at src
    exact (Finset.mem_union.mp src).elim (fun h => ⟨false,List.mem_toFinset.mp h⟩)
      (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨d,h⟩ := side_
  obtain ⟨v,hv,rfl⟩ := ready.find h
  obtain ⟨e,he,_,pt,where_⟩ := ready.members hv
  exact ⟨e,he,pt,where_⟩

theorem distinct (ready : Creation.Ready m I dir l r A B entries) :
    Set.InjOn (locate entries) {p | p∈I.visible} := by
  intro p hp q hq same
  obtain ⟨e,he,a,x⟩ := entry ready hp
  obtain ⟨f,hf,b,y⟩ := entry ready hq
  have id := List.inj_on_of_nodup_map ready.handles he hf (x.symm.trans (same.trans y))
  rw [a,b,id]

theorem align (loc : LocatorTable) (ok : loc.Valid I) {g : Point → ℕ}
    (good : Set.InjOn g {p | p∈I.visible}) :
    ∃π : Equiv.Perm ℕ,∀p∈I.visible,π (loc.locate p)=g p := by
  let S := ↥(I.visible.toFinset)
  have mem (p : S) : p.val∈I.visible := List.mem_toFinset.mp p.property
  obtain ⟨π,h⟩ := Equiv.Perm.exists_extending_pair (fun p : S => loc.locate p.val) (fun p => g p.val)
    (fun x y eq => Subtype.ext (LocatorTable.injOn ok (mem x) (mem y) eq))
    (fun x y eq => Subtype.ext (good (mem x) (mem y) eq))
  exact ⟨π,fun p hp => h ⟨p,List.mem_toFinset.mpr hp⟩⟩

end DCH.Merger.Physical.Handle
