module

public import DCH.Hull.ChartSlotGroveRead
import Mathlib.Tactic

/-! A successful invocation extends the recursive witness with the two cached mergers from this exact heap trace. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Group.Native.Work}

open Merger.Physical.BridgeCode (Script Atom ops assign)
theorem take_runs (hs : Merger.Spec op rep φ C) (s : Group.Native.Work)
    (ok : Group.Native.Ready d s.heap (x::y::xs) (l::r::bs) (fork a x y::zs) b)
    (ports : Ports s (fork a x y::zs) b)
    (queue : Queue hs ranks pool d s.heap (x::y::xs) (l::r::bs))
    (part : a∈pool)
    (apart : Disjoint l.lines r.lines) (balanced : l.weight=r.weight) :
    let z := (BlockState.primary hs).join l r
    ∃t,invoke.Runs s t (134*z.time+19) (s.size+3*z.time) ∧
      Group.Native.Ready d t.heap (xs++[fork a x y]) (bs++[z.ret]) zs b ∧ Ports t zs b ∧ Saved s t ∧
      Queue hs ranks pool d t.heap (xs++[fork a x y]) (bs++[z.ret]) ∧
      (∀i∈s.heap,i≠a → t.heap.lookup i=s.heap.lookup i) ∧
      (∀i row,s.heap.lookup i=some row → ∃v,t.heap.lookup i=some v ∧ v 0=row 0 ∧ v 2=row 2) := by
  obtain ⟨f,i,j,A,B,load_,heap,saved,lp,rp,left,right,tail⟩ := read_pair ok ports queue
  have lo : Family hs ranks pool d f.heap l i A := by rw [heap];exact left
  have hi : Family hs ranks pool d f.heap r j B := by rw [heap];exact right
  obtain ⟨one,two⟩ := present ok
  obtain ⟨v,_,_,_,join,⟨made,index⟩,ext,top,_,_,present_,⟨result⟩⟩ :=
    Prepare.Operand.Index.create_runs hs f.base one two apart (lo.current.rootAt lp) (hi.current.rootAt rp) rfl rfl
  let u := v.extend f.extra
  have call := Prepare.Operand.Index.join.bank_runs f.extra join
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
  have fresh := (lo.combine hi apart made index balanced).write (w:=u.reg 13) part hit (ok.writable old)
  have miss := ok.unused.2
  simp only [List.map_cons,List.mem_cons,not_or] at miss
  have pushed : Current hs ranks pool d (patch u.heap a row (u.reg 13)) (fork a x y)
      ((BlockState.primary hs).join l r).ret :=
    ⟨_,_,_,Finmap.lookup_insert _,top,fresh⟩
  refine ⟨written u a row (atHead zs b),run_.mono (by omega) ?_,
    ok.advance old hit present_ result,c,back.trans same,
    List.rel_append (tail.advance old part hit miss.2.2 (ok.writable old)) (.cons pushed .nil),?_,?_⟩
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


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
