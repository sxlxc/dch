module

public import DCH.JoinDelete.ExtractorInitialize
public import DCH.JoinDelete.ExtractorMixed
import Mathlib.Tactic

/-! A waiting packet can share coordinate records with the sources.
Only its list cells must be separate from the two input spines. -/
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

variable {xs : List Cell} {a : CallResult Cache}

theorem Startup.Initialized.waiting
    (init : Startup.Initialized D u t I dir l r A B a loc)
    (lhs : Chain u.heap 1 A) (rhs : Chain u.heap 1 B)
    (ch : Chain u.heap 1 xs) (away : (xs.map Cell.addr).Disjoint (addresses A B)) :
    Chain t.heap 1 xs := by
  induction xs with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨row,lk,b,n,base,rest⟩ := ch
    have off : c.base∉addresses A B := by
      intro hit
      obtain ⟨q,hq,name⟩ := List.mem_map.mp hit
      exact base_not_shell base ((List.mem_append.mp hq).elim
        (Chain.hasPayload lhs) (Chain.hasPayload rhs)) name.symm
    obtain ⟨coords,coord,x,y⟩ := base
    exact ⟨row,init.frame _ _ lk (away List.mem_cons_self),b,n,
      ⟨coords,init.frame _ _ coord off,x,y⟩,ih rest (fun _ hi => away (.tail _ hi))⟩

def enterCall (t : Local) (handle : ℕ) (w : Word) : Local :=
  (t.put 0 (.ptr handle)).put 1 w

theorem Startup.Initialized.edit
    (init : Startup.Initialized D u t I dir l r A B a loc)
    (lhs : Chain u.heap 1 A) (rhs : Chain u.heap 1 B)
    (ch : Chain u.heap 1 xs) (separate : (xs.map Cell.addr).Disjoint (addresses A B))
    (pts : xs.map Cell.point=L) (bases : ∀c∈xs,c.base=D.base c.point)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive after_) :
    ∃v ans next,Response Zig.algorithm D dir (enterCall t (loc.locate p) (head xs)) v a.state I loc d p L ans next := by
  have pk := init.waiting lhs rhs ch separate
  refine mixed init.pair.1 init.stored (by simp [enterCall,Store.put,Function.update])
    (by simp [enterCall,Store.put,Function.update,init.root]) ⟨xs,rfl,pk,pts,bases⟩ legal away dis ?_ (funded init.executed)
  intro q hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pts ▸ hit)
  obtain ⟨row,lk,_⟩ := (Chain.hasPayload ch hx).2
  rw [←bases _ hx]
  exact fun inside => init.fresh _ inside (Finmap.mem_of_lookup_eq_some lk)

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
