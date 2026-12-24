module

public import DCH.JoinDelete.ExtractorRouteAttachFlags
import Mathlib.Tactic

/-! Write root visibility bits after the two locator stack walks. -/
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
theorem Lit.initial (effect : Lit x.heap k xs) (ix : Index D x y slots F)
    (data : xs.map Cell.point=UpperChain F) (bases : ∀c∈xs,c.base=D.base c.point)
    (old : Signals D x.heap F live (fun _ => False)) :
    Signals D k F live (fun q => q∈UpperChain F) := by
  intro q hq
  have mem : D.base q∈xs.map Cell.base ↔ q∈UpperChain F := by
    rw [←data]
    constructor
    · intro hit
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
      have found : c.point∈UpperChain F := data ▸ List.mem_map_of_mem hc
      have here := upperVertices_subset _ (mem_upperChain.mp found)
      exact List.mem_map.mpr ⟨_,hc,ix.base_eq here hq ((bases c hc).symm.trans eq)⟩
    intro hit
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨c,hc,(bases _ hc).trans (congrArg D.base eq)⟩
  obtain ⟨mark,seen⟩ := old _ hq
  obtain ⟨row,lk,_,_⟩ := (ix _ hq).base
  change x.heap.lookup (D.base q)=some row at lk
  unfold FingerTree.Code.read at mark seen ⊢
  rw [effect]
  by_cases hit : q∈UpperChain F
  · simp [mem,hit,lk,flag,Function.update] at mark ⊢
    exact mark
  simp only [mem,hit,ite_false]
  exact ⟨mark,by simpa using seen⟩

theorem Based.homes (old : Based D h F slots) : Homes D h F :=
  fun _ hq => JoinFork.stack_live (old _ hq).2 _ List.mem_cons_self

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ} {init₀ init₁ : CallResult Cache}
local notation "wired_" => Wired D m l r thirdRoot (leafPoints xs) R U N V slots n n' k' x y init₀ init₁

theorem Attached.light
    (act : Attached D h (x.movedTo n'.heap) y n' l' r' (leafPoints xs∪R) U A B slots k')
    (active : Active D h (x.movedTo k'.heap) (y.movedTo k'.heap) pool_
      (added (added slots A) B) l' r' l xs R U false false)
    (old : Based D h pool_ slots) (prior : Signals D h pool_ live (fun _ => False)) :
    ∃z : Mem,(advertise.bank 4).Runs k' z (5*B.length+9) k'.size ∧ Lit k'.heap z.heap B ∧
      z.reg 0=head B ∧ z.reg 13=.ptr r' ∧ Chain z.heap 1 B ∧ z.size=k'.size ∧
      Signalled D h (x.movedTo z.heap) (y.movedTo z.heap) pool_
        (added (added slots A) B) l' r' l xs R U false false live := by
  obtain ⟨signs,first,chain⟩ := act.flags old live prior
  obtain ⟨t,go,head_,out,effect,size⟩ := advertise_runs (src:=Store.base (K:=4) k') first chain
  have full := advertise.bank_runs (Store.extra (R:=12) (K:=4) k') go
  rw [Store.extend_base] at full
  have data := act.setup.right.points
  have names := act.setup.right.handles
  have inside (c : Cell) (mem : c∈B) : c.base∈h.keys := by
    rw [names _ mem]
    have seen : c.point∈UpperChain pool_ := data ▸ List.mem_map_of_mem mem
    exact old.homes _ (upperVertices_subset _ (mem_upperChain.mp seen))
  refine ⟨_,full,effect,head_,act.root,out,size,?_,old.homes,?_⟩
  · exact (effect.bits chain inside).active (x:=x.movedTo k'.heap) (y:=y.movedTo k'.heap) active
  exact effect.initial active.index data names signs

theorem Wired.light (init : wired_) (leaf : Promote.Leaf D m.heap l xs)
    (owners : Owners m.heap l xs) (old : Based D m.heap pool_ slots)
    (clear : Clear pool_ slots l xs) (prior : Signals D m.heap pool_ live (fun _ => False)) :
    ∃l' r' A B,∃z : Mem,
      Attached D m.heap (x.movedTo n'.heap) y n' l' r' (leafPoints xs∪R) U A B slots k' ∧
      (advertise.bank 4).Runs k' z (5*B.length+9) k'.size ∧ Lit k'.heap z.heap B ∧
      z.reg 0=head B ∧ z.reg 13=.ptr r' ∧ Chain z.heap 1 B ∧ z.size=k'.size ∧
      Signalled D m.heap (x.movedTo z.heap) (y.movedTo z.heap) pool_
        (added (added slots A) B) l' r' l xs R U false false live ∧
      setupTime init₀ init₁ A B+1+(5*B.length+9)+equity (x.movedTo z.heap) (y.movedTo z.heap)≤
        (birthRate Books.rate+106)*(1+N+V) := by
  obtain ⟨l',r',A,B,act,active,bill⟩ := init.activate leaf owners old clear
  obtain ⟨z,go,effect,head_,root,chain,size,ready⟩ := act.light active old prior
  refine ⟨l',r',A,B,z,act,go,effect,head_,root,chain,size,ready,?_⟩
  obtain ⟨_,_,C,E,low,_,high⟩ := init.init.run
  have count := congrArg List.length (act.setup.right.points.trans high.hull.points.symm)
  rw [List.length_map,List.length_map] at count
  have a := low.count
  have b := high.count
  change setupTime init₀ init₁ A B+1+(5*B.length+9)+equity (x.movedTo k'.heap) (y.movedTo k'.heap)≤_
  rw [Nat.add_mul] at bill ⊢
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
