module

public import DCH.JoinDelete.ExtractorSplice
public import DCH.Machine.Call
import Mathlib.Tactic

/-! Maintain the extractor leaf count in field two in the same call that removes its occurrence. The time bound uses determinism of the actual leaf execution. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

open Merger.Physical.BridgeCode (Script Atom)
variable {out : List Cell} {owner : ℕ}

theorem same_return {P : Routine 16 9} {j : Mem} {t₁ p₁ t₂ p₂}
    (x : P.Runs m n t₁ p₁) (y : P.Runs m j t₂ p₂) : n=j := by
  obtain ⟨_,a,c,_⟩ := x.call
  obtain ⟨_,b,d,_⟩ := y.call
  exact a.symm.trans ((congrArg P.memory (c.unique d).1).trans b)

theorem leaf_elapsed {t₁ p₁}
    (src : Thread m.heap owner (pre++pivot::post))
    (base : m.reg 0=.ptr pivot.base) (root : m.reg 1=.ptr owner)
    (inv : FingerTree.Code.read m.heap pivot.base 6=some (.ptr pivot.addr))
    (run : leaf.Runs m n t₁ p₁) :
    leaf.Runs m n 33 m.size ∧
    FingerTree.Code.read n.heap owner 2=FingerTree.Code.read m.heap owner 2 ∧
    ∀i∉owner::(pre++pivot::post).map Cell.addr,∀f,FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨k,call,removed,_,_,field,away⟩ :=
    LeafRemove.remove (Store.base (K:=6) m) src base root inv
  let u := k.extend (Store.extra (R:=10) (K:=6) m)
  let z := (u.put 2 (.ptr pivot.addr)).put 0 .nil
  have native := LeafRemove.program.bank_runs (Store.extra (R:=10) (K:=6) m) call
  rw [Store.extend_base] at native
  have ret : leafReturn.exec u=some z := by
    simp [leafReturn,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,show u.reg 6=.ptr pivot.addr from removed,z]
  have short : leaf.Runs m z 33 m.size :=
    (Routine.seq_runs 0 native (leafReturn.sound 0 ret).1).mono le_rfl (max_le le_rfl call.output_size)
  rw [same_return run short]
  exact ⟨short,field _ _ (by decide) (by decide),away⟩

def decrement : ExtractorMove.Code := BridgeCode.ops [.read 1 2 3,.assignment (.constant 1 4),
    .assignment (.arithmetic .sub 3 4 3),.write 1 2 3]

def countedLeaf : Routine 16 9 := .seq 0 (decrement.code 0) leaf

theorem decrement_runs {len : ℕ}
    (arg : m.reg 1=.ptr owner)
    (count : FingerTree.Code.read m.heap owner 2=some (.scalar (len+1 : ℕ))) :
    ∃ j,(decrement.code 0).Runs m j 8 m.size ∧ j.size=m.size ∧
      j.reg 0=m.reg 0 ∧ j.reg 1=m.reg 1 ∧ j.reg 2=m.reg 2 ∧
      Preserves m.heap j.heap 2 ∧ FingerTree.Code.read j.heap owner 2=some (.scalar len) ∧
      ∀i,i≠owner → j.heap.lookup i=m.heap.lookup i := by
  obtain ⟨row,lk,old⟩ := fetch count
  let reg := ((m.put 3 (.scalar (len+1 : ℕ))).put 4 (.scalar 1)).put 3 (.scalar len)
  let j : Mem := ⟨reg.reg,m.heap.insert owner (Function.update row 2 (.scalar len))⟩
  have ev : decrement.exec m=some j := by
    simp [decrement,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      arg,lk,old,j,reg,Store.put,Function.update]
  have kept : Preserves m.heap j.heap 2 := .edit lk ..
  exact ⟨j,(decrement.sound 0 ev).1,congrArg Finset.card kept.1.symm,rfl,rfl,rfl,kept,
    by simp [FingerTree.Code.read,j],fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩

theorem counted_descent {len : ℕ} (live : Point→Bool) (d : Physical.Directory)
    (rep : Storage→ℕ→Cache→Inputs→LocatorTable→Prop) (cap : ℕ) (h : Storage)
    (pre post : List Cell) (v : Cell) (time units node slot dir : ℕ) (cache : Cache) (I : Inputs) (loc : LocatorTable)
    (src : SourceSplice.Thread h node (pre++v::post))
    (points : (pre++v::post).map Cell.point=UpperChain ((pre++v::post).map Cell.point).toFinset)
    (base : v.base=d.base v.point) (inv : FingerTree.Code.read h v.base 6=some (.ptr v.addr))
    (bottom : FingerTree.Code.read h v.addr 5=some .nil)
    (above : FingerTree.Code.read h v.addr 4=some (.ptr slot))
    (handle : FingerTree.Code.read h slot 3=some (.ptr (loc.locate v.point)))
    (parent : FingerTree.Code.read h (loc.locate v.point) 8=some (.ptr dir))
    (away : loc.locate v.point∉node::(pre++v::post).map Cell.addr)
    (count : FingerTree.Code.read h node 2=some (.scalar (len+1 : ℕ)))
    (resident : ∀ k, FingerTree.Code.read k node 2=some (.scalar len) → (∀ i∉node::(pre++v::post).map Cell.addr,∀ f,
        FingerTree.Code.read k i f=FingerTree.Code.read h i f) → rep (unwound k slot v.addr) dir cache I loc) :
    Descent countedLeaf (CheckedRun.atForm publicOps live .leaf) d live rep cap h
      ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩ v.point node v.addr slot dir cache I loc := by
  intro m heap arg root here hit size
  subst h
  obtain ⟨j,dec,sz,r0,r1,r2,fr,updated,keep⟩ := decrement_runs root count
  have next : Thread j.heap node (pre++v::post) :=
    ⟨src.forward.copy fun i _ => fr.2 i 1 (by decide),
      src.backward.copy fun i _ => fr.2 i 8 (by decide),src.unique,
      fr.chain (by decide) (by decide) (by decide) src.cells⟩
  have pointer := (fr.2 _ 6 (by decide)).trans inv
  have entry := leaf_descent publicOps live d (fun _ _ _ _ _ => True)
    cap j.heap pre post v time units node slot dir cache I loc next points base pointer
    ((fr.2 _ 5 (by decide)).trans bottom) ((fr.2 _ 4 (by decide)).trans above)
    ((fr.2 _ 3 (by decide)).trans handle) ((fr.2 _ 8 (by decide)).trans parent)
    away (fun _ _ => trivial)
  obtain ⟨n,t,go,mon,step,del,packet,slot_,back,tag,atDir,dead,_⟩ :=
    entry j rfl (r0.trans arg) (r1.trans root) (r2.trans here) hit (sz ▸ size)
  obtain ⟨short,now,away_⟩ := leaf_elapsed next ((r0.trans arg).trans (congrArg Word.ptr base.symm))
    (r1.trans root) pointer go
  obtain ⟨_,elapsed,moves,_⟩ := leaf_trace step points
  refine ⟨n,t,(Routine.seq_runs 0 dec short).mono ?_ ?_,mon,step,del,packet,slot_,back,tag,atDir,
    dead,resident _ (now.trans updated) ?_⟩
  · simp only [ForkPath.clock,unitCost,elapsed,moves,Nat.mul_add];omega
  · rw [sz];exact max_le size size
  · intro i hi f
    have ne : i≠node := fun eq => hi (eq ▸ List.mem_cons_self)
    rw [away_ i hi f]
    simp [FingerTree.Code.read,keep _ ne]

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
