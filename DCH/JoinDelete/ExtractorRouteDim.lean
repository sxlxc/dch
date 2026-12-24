module

public import DCH.JoinDelete.JoinVisibilityClear
import Mathlib.Tactic

/-! Clear a child root chain starting from its header pointer. The three root registers survive. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

open BridgeCode (Script Atom ops)
variable {m n : Mem} {idx : Fin 16}
def Dark (h k : Storage) (xs : List Cell) :=
  ∀i,k.lookup i=if i∈xs.map Cell.base then (h.lookup i).map (fun r => Function.update r 4 .nil)
    else h.lookup i

def oldHead (idx : Fin 16) : Script 16 9 :=
  BridgeCode.ops [.read idx 1 0,.assignment (.clear 1),.assignment (.clear 7)]

def dim (idx : Fin 16) : Routine 16 9 :=
  .seq 0 ((oldHead idx).code 0) (JoinVisibility.darken.bank 6)

theorem dim_runs (idx : Fin 16) (arg : m.reg idx=.ptr l)
    (thread : Thread m.heap l xs) :
    ∃n,(dim idx).Runs m n (5*xs.length+11) m.size ∧ Dark m.heap n.heap xs ∧
      n.size=m.size ∧ n.reg 12=m.reg 12 ∧ n.reg 15=m.reg 15 ∧ n.reg 14=m.reg 14 := by
  have head_ : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  have hd := thread.forward.1
  rw [head_] at hd
  obtain ⟨row,lk,start⟩ := fetch hd
  let u := ((m.put 0 (head xs)).put 1 .nil).put 7 .nil
  have first : (oldHead idx).exec m=some u := by
    simp [oldHead,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,arg,u,Store.put,lk,start]
  obtain ⟨v,go,keys,out⟩ := JoinVisibility.darken_runs (Store.base (K:=6) u) xs
    rfl rfl rfl thread.cells
  have run := JoinVisibility.darken.bank_runs (Store.extra (R:=10) (K:=6) u) go
  rw [Store.extend_base] at run
  have full := Routine.seq_runs 0 ((oldHead idx).sound 0 first).1 run
  refine ⟨_,full.mono ?_ (max_le (le_refl _) (le_refl _)),out,congrArg Finset.card keys,rfl,rfl,rfl⟩
  change 6+1+(5*xs.length+4)≤_
  omega

theorem Dark.append {H : Storage} (one : Dark h H A) (two : Dark H k B) :
    Dark h k (A++B) := by
  intro i
  rw [two,one]
  by_cases a : i∈A.map Cell.base <;> by_cases b : i∈B.map Cell.base <;>
    simp [a,b,Function.comp_def,Function.update_idem]

theorem Dark.read (e : Dark h k xs) (i : ℕ) (f : Fin 9) (ne : f≠4) : rd k i f=rd h i f := by
  unfold FingerTree.Code.read
  rw [e]
  split
  · cases h.lookup i <;> simp [Function.update_of_ne ne]
  rfl

theorem Dark.bits (e : Dark h k xs) (ls : ∀c∈xs,Base h c) : Bits h h k := by
  refine ⟨?_,?_,fun i f _ => e.read i f⟩
  · intro i hi
    rw [e,Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr hi)]
    simp
  intro i j ptr
  rw [e,ite_eq_right]
  intro hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
  obtain ⟨r,lk,x,_⟩ := ls _ hc
  have a : rd h c.base 0=some (.scalar c.point.1) := Option.map_eq_some_iff.mpr ⟨_,lk,x⟩
  cases Option.some.inj (a.symm.trans ptr)

variable {H : Storage} {visible : Point → Prop}

theorem Bits.thread (e : Bits h H k) (old : Thread H l xs) : Thread k l xs := by
  have fw := old.forward.copy (k:=k) (fun _ _ => e.fields _ 1 (by decide) (by decide))
  have bw := old.backward.copy (k:=k) (fun _ _ => e.fields _ 8 (by decide) (by decide))
  refine ⟨fw,bw,old.unique,build_chain _ fw.2 ?_⟩
  intro c hc
  have mem := Chain.hasPayload old.cells hc
  exact ⟨(e.fields _ 0 (by decide) (by decide)).trans mem.1,e.base mem.2⟩

theorem Bits.based (e : Bits h H k) (old : Based D H F slots) : Based D k F slots :=
  fun p hp => ⟨e.base (old p hp).1,e.stack (old p hp).2⟩

theorem Dark.clear (e : Dark h k xs) (known : Based D h F slots)
    (old : Signals D h F live visible) (covered : ∀q∈F,visible q → D.base q∈xs.map Cell.base) :
    Signals D k F live (fun _ => False) := by
  intro q hq
  obtain ⟨a,b⟩ := old _ hq
  refine ⟨(e.read _ 3 (by decide)).trans a,?_⟩
  obtain ⟨row,lk,_,_⟩ := (known _ hq).1
  change h.lookup (D.base q)=some row at lk
  unfold FingerTree.Code.read
  rw [e]
  split
  · simp [lk,flag]
  · rename_i miss
    have unseen := mt (covered q hq) miss
    unfold FingerTree.Code.read at b
    simpa [unseen] using b

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
