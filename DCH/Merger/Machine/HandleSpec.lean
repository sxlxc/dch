module

public import DCH.Merger.Machine.HandleOperations
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Transport of all of Theorem 4 through the public address choice.
Both sides inherit the original replacement potential. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Handle
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}
  {m : Memory} {dir l r : ℕ} {A B : List Cell} {entries : List Item}

theorem specification (spec : Spec op rep φ C) :
    Spec (ops op) (Rep op rep) (potential φ) (C+412) where
  locators s I loc h := by
    have ok := fun p vis => lookup (p:=p) spec h vis
    exact ⟨fun p vis => by rw [h.2.1]; exact ok p vis, ok⟩
  live s I loc h := by
    obtain ⟨id,_,raw,h,_⟩ := h
    have old := spec.live _ _ _ h
    change op.space s.core+charge s.input≤_
    rw [id,charge,Nat.add_mul];omega
  create_total I legal := by
    obtain ⟨_,_,_,start,good⟩ := Started.total legal
    obtain ⟨ans,ran,_⟩ := realize spec legal start good
    exact ⟨ans,ran⟩
  create_correct I legal ans run := by
    obtain ⟨r,π,g,time,peak,ran,started,_,rfl⟩ := run
    obtain ⟨raw,ok,out,work,space⟩ := spec.create_correct I legal r ran
    obtain ⟨t,z⟩ := started.bound legal
    refine ⟨⟨π ∘ raw.locate,readAt op ⟨r.state,I,π,r.time+firstPass I⟩⟩,⟨rfl,rfl,raw,ok,fun _ _ => rfl⟩,?_,?_,?_⟩
    · simp only [make,out,List.map_map]
    all_goals dsimp only [make,potential,firstPass] at *; rw [Nat.add_mul]; omega
  replace_total s I loc h d p L legal := by
    have found := lookup spec h legal.exposed
    obtain ⟨_,_,raw,ok,names⟩ := h
    obtain ⟨r,ran⟩ := spec.replace_total _ _ _ ok d p L legal
    refine ⟨_,p,r,s.names,found,?_,fun _ _ _ _ _ => rfl,rfl⟩
    rw [names p legal.exposed,Equiv.symm_apply_apply]
    exact ran
  replace_correct s I loc h d p L legal ans run := by
    have found := lookup spec h legal.exposed
    obtain ⟨id,_,raw,ok,names⟩ := h
    obtain ⟨x,r,π,eq,ran,kept,rfl⟩ := run
    obtain rfl := Option.some.inj (found.symm.trans eq)
    rw [names p legal.exposed,Equiv.symm_apply_apply] at ran
    obtain ⟨next,posted,out,same,work,peak⟩ := spec.replace_correct _ _ _ ok d p L legal r ran
    let J := I.replace d p L
    refine ⟨⟨π ∘ next.locate,readAt op ⟨r.state,J,π,0⟩⟩,?_,?_,?_,?_,?_⟩
    · rw [id]
      exact ⟨rfl,rfl,next,posted,fun _ _ => rfl⟩
    · simp only [make,out,List.map_map]
    · intro q prior after
      change π (next.locate q)=loc.locate q
      rw [same q prior after,names q prior]
      rw [id] at kept
      exact kept _ _ ((spec.locators _ _ _ ok).2 q prior) (by rw [id]; exact prior) after
    · simp only [make,potential,List.length_map,Nat.add_mul]; omega
    · simp only [make,charge,id,Nat.add_mul]; omega

end DCH.Merger.Physical.Handle
