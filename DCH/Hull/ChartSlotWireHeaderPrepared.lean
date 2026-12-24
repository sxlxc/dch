module

public import DCH.Hull.ChartSlotWireHeaderDirectory
public import DCH.Merger.Machine.CreatePublic
public import DCH.Machine.Call
import Mathlib.Tactic

/-! The setup and alignment phases leave header fields empty as initialized. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Reset
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

variable {m n k : Memory} {time peak time' peak' dir l r : ℕ}
  {A B : List Cell} {es : List Item}

theorem unique {a : Fragment} (first : a.Runs m n time peak)
    (second : a.Runs m k time' peak') : n=k := by
  obtain ⟨c,_,_⟩ := Trace.call first a.halt
  obtain ⟨e,_,_⟩ := Trace.call second a.halt
  have eq := (c.unique e).1
  exact congrArg (fun x : (withCode a.code).State => (⟨x.reg,x.heap⟩ : Memory)) eq

theorem prepare_blank (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (left : Increasing A) (right : Increasing B)
    (run : prepare.Runs m n time peak) (state : Prepared n dir l r A B es) :
    FingerTree.Code.read n.heap dir 2=some .nil ∧
    ∀i∈[dir,l,r],FingerTree.Code.read n.heap i 0=some .nil := by
  obtain ⟨dir',l',r',u,first,regs,dd,sl,sr,_,_,_,away,_,private_,_⟩ :=
    setup_framed m A B lhs rhs a b nd
  obtain ⟨z,es',go,out⟩ := Alignment.build A B u regs sl.cells sr.cells left right nd
  have ar : alignment.Runs u z _ _ := go
  obtain rfl := unique run (Fragment.join first ar)
  obtain rfl := Word.ptr.inj (state.roots.current.symm.trans out.ready.directory)
  have header (d) := out.effect.read _ _ _ (dd.header d) (.inr (by cases d <;> decide))
  have leftName : l=l' :=
    Word.ptr.inj (Option.some.inj (state.roots.leftHeader.symm.trans (header false)))
  have rightName : r=r' :=
    Word.ptr.inj (Option.some.inj (state.roots.rightHeader.symm.trans (header true)))
  subst l' r'
  constructor
  · obtain ⟨d,z,go,root,blank⟩ := setup_directory m A B lhs rhs a b
    obtain rfl := unique first go
    obtain rfl := Word.ptr.inj (regs.directory.symm.trans root)
    exact out.effect.read _ _ _ blank (.inl away)
  intro i hi
  have live : i∈u.heap.keys := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact Finmap.mem_of_lookup_eq_some (fetch (dd.header false)).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (fetch sl.forward.1).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (fetch sr.forward.1).choose_spec.1
  exact out.effect.read i 0 _ (setup_blank first (private_ _ hi) live) (.inr (by decide))

end DCH.Merger.Physical.SharedHandle.Creation.Reset
