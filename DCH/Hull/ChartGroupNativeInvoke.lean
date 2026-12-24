module

public import DCH.Hull.ChartGroupNativeCommit
import Mathlib.Tactic

/-! One machine invocation of the two merger creations at a primary
join. Work and peak are charged to the exact queue operation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {s t : Work}

theorem invoke_runs (hs : Merger.Spec op rep φ C) (s : Work)
    (ok : Ready d s.heap (x::y::xs) (l::r::bs) (fork a x y::zs) b)
    (ports : Ports s (fork a x y::zs) b)
    (apart : Disjoint l.lines r.lines) :
    let z := (BlockState.primary hs).join l r
    ∃t,invoke.Runs s t (134*z.time+19) (s.size+3*z.time) ∧
      Ready d t.heap (xs++[fork a x y]) (bs++[z.ret]) zs b ∧ Ports t zs b ∧ Saved s t ∧
      (∀i∈s.heap,i≠a → t.heap.lookup i=s.heap.lookup i) ∧
      (∀i row,s.heap.lookup i=some row → ∃v,t.heap.lookup i=some v ∧ v 0=row 0 ∧ v 2=row 2) := by
  obtain ⟨f,load_,heap,saved,one,two,⟨lo⟩,⟨hi⟩⟩ := fetch_runs s ok ports.next
  obtain ⟨v,_,_,_,join,_,ext,_,_,_,present,⟨result⟩⟩ :=
    Slot.Primary.Grove.Prepare.Operand.Index.create_runs hs f.base one two apart lo hi rfl rfl
  let u := v.extend f.extra
  have call := Slot.Primary.Grove.Prepare.Operand.Index.join.bank_runs f.extra join
  rw [Store.extend_base] at call
  have old : Extends s.heap u.heap := by rw [←heap];exact ext
  have regs : u.extra=s.extra := by
    have eq : u.extra=f.extra := by
      funext i;change u.reg (Fin.natAdd 16 i)=_
      simp [u,Store.extend,Fin.addCases_right]
    exact eq.trans saved

  obtain ⟨ptr,stop,back⟩ := kept regs
  obtain ⟨row,rd,next,_⟩ := ok.pending.1
  have hit : u.heap.lookup a=some row := old _ _ rd
  obtain ⟨write_,c,same⟩ := commit_runs u (ptr.trans ports.next) (stop.trans ports.stop) hit next
  have run_ := Routine.seq_runs 11 load_ (Routine.seq_runs 11 call write_)
  have size : f.base.size=s.size := by change f.heap.keys.card=_;rw [heap];rfl
  rw [size] at run_
  refine ⟨written u a row (atHead zs b),run_.mono (by omega) ?_,
    ok.advance old hit present result,c,back.trans same,?_,?_⟩
  · have := call.output_size
    change u.size≤f.base.size+_ at this
    omega
  · intro i hi ne
    obtain ⟨v,read_⟩ := Finmap.mem_iff.mp hi
    exact (Finmap.lookup_insert_of_ne _ ne).trans ((old _ _ read_).trans read_.symm)
  · intro i w read_
    by_cases eq : i=a
    · subst i
      change s.heap.lookup a=some row at rd
      cases Option.some.inj (read_.symm.trans rd)
      exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
    · exact ⟨w,(Finmap.lookup_insert_of_ne _ eq).trans (old _ _ read_),rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
