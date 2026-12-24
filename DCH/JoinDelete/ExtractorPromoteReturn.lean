module

public import DCH.JoinDelete.ExtractorPromoteBalanced
import Mathlib.Tactic

/-! The first checked deletion after a two-leaf rebuild, with both original and returned merger locators and the parent continuation on the same heap. -/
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

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell} {m : Local}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

variable {initial : Storage} {allRows : List Cell}

variable {parent : ℕ} {ys : List Point} {sib : Node Cache}
  {cm : Cache} {tab : LocatorTable} {z : TraversalState Cache}
  {s : Mem} {take : Bool}

def delete (take : Bool) : Routine 16 9 :=
  checkedFirst take (ForkPath.resume (fun _ => countedLeaf) Zig.algorithm)
    (.seq 0 (prepare (program.bank 6)) ExtractorInstall.program)

/-- One checked deletion at the rebuilt extractor. Both point sets
are leaves. The argument is the point base and the child packet is empty. -/
def Returned (D : Physical.Directory) (live : Point → Bool) (parent node owner : ℕ)
    (outer : List Cell) (s : Mem) (z : TraversalState Cache) (sib : Node Cache)
    (ys : List Point) (cm : Cache) (tab : LocatorTable) (p : Point) (take : Bool) : Prop :=
  let T := ys.toFinset.erase p
  let delta := newlyVisible z.store (z.store.erase p)
  ∃ (n : Mem) (b : TraversalState Cache) (ticks dir : ℕ)
      (ans : CallResult Cache) (next : LocatorTable) (pre post : List Cell) (v : Cell) (k : Storage),
    (delete take).Runs s n ticks (s.size+4*z.store.card) ∧ b.store=z.store.erase p ∧
    CheckedRun.atForm publicOps live (.branch true .leaf .leaf) z p b delta ∧
    Counts n.heap parent node owner sib.store T ∧ n.reg 12=.ptr parent ∧
    outer=pre++v::post ∧ v.point=p ∧ Active D parent pre post v k b ∧
    Extends k n.heap ∧ n.reg 2=.ptr v.addr ∧
    (take=true → Packet D n.heap delta (n.reg 0) ∧ PacketCopy.FreshPacket D k n.heap delta (n.reg 0)) ∧
    Paired D dir k ans.state (inputsAt true T sib.store) next ∧
    Paired D dir n.heap ans.state (inputsAt true T sib.store) next ∧
    (∃u w : Local,Response Zig.algorithm D dir u w cm (inputsAt true ys.toFinset sib.store)
      tab true p [] ans next) ∧ ans.output=delta.map next.locate ∧
    ticks+credit_ ans.state≤credit_ cm+(billed_+2114)*(1+delta.length)

theorem returned
    (call : Decision D live (CheckedRun.atForm publicOps live .leaf) parent owner node outer
      s z sib ys cm tab p take (ForkPath.resume (fun _ => countedLeaf) Zig.algorithm))
    (stable : ¬needsExtraction sib.store (ys.toFinset.erase p)) :
    Returned D live parent node owner outer s z sib ys cm tab p take := by
  obtain ⟨n,b,ticks,dir,ans,next,pre,post,v,k,_,after,counts,arg,split,point,active,ext,slot,packet,
    held,paired,edit,ordered,_,keep,_,work⟩ := call
  obtain ⟨go,done_⟩ := keep (.seq 0 (prepare (program.bank 6)) ExtractorInstall.program) .leaf stable
  refine ⟨_,b,ticks+21,dir,ans,next,pre,post,v,k,go,after,done_,counts,?_,split,point,active,
    ext,?_,?_,held,paired,edit,ordered,work⟩
  · simpa [loaded,Store.put,Function.update] using arg
  · simpa [loaded,Store.put,Function.update] using slot
  · intro yes
    simpa [loaded,Store.put,Function.update] using packet yes

variable {mem : Mem} {pivot : Cell} {ps : List Point} {send : Bool} {X₀ : List Point}
local notation "entry_" => Entry D live send mem a X₀ parent node owner pivot ps
local notation "moves_" => (vertexFinset a.store ∩ vertexFinset (a.store∪X₀.toFinset))
local notation "allow_" => (mem.size + 9*Finset.card moves_+3)
local notation "step_" => (CheckedRun.atForm publicOps live Form.leaf)

theorem Entry.checked (e : entry_) (cacheState : Cache) (table : LocatorTable)
    (source : mem.reg 12=.ptr parent) (counts : Counts mem.heap parent node owner a.store X₀.toFinset)
    (old : Disjoint a.store X₀.toFinset) (vis : X₀.toFinset⊆vertexFinset (a.store∪X₀.toFinset)) (need : needsExtraction a.store X₀.toFinset)
    (alive : ∀q∈a.store,q∉vertexFinset (a.store∪X₀.toFinset) → live q=true)
    (absent : pivot.point∉a.store∪X₀.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X₀) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation (program.bank 6)).Runs mem n (ForkPath.clock z-ForkPath.clock u) allow_ ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true .leaf .leaf) step_ u z ∧ Rebuilt (Placed D e.outer owner) publicOps D e.site.rep a X₀ parent owner e.outer n.heap z ∧
      Origin D parent owner e.outer e.site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent ∧
      ∃sib ys cm tab,z.tree=.fork sib (.leaf ys) cm tab ∧
      z.store=a.store∪X₀.toFinset ∧
      ∀p∈UpperChain z.store,∀take,Returned D live parent node owner e.outer
        (n.put 0 (.ptr (D.base p))) z sib ys cm tab p take := by
  obtain ⟨n,z,go,mon,check,layout_,origin,packet,slot,dead,node_,sib,ys,cm,tab,tree,visit⟩ :=
    e.invoke cacheState table source counts old vis need absent
  have valid : a.tree.Valid layout := by rw [e.tree];exact e.leaf.points
  have canonical : vertexFinset a.store=a.store := by
    rw [TraversalState.store,e.tree,Node.store,←upperChain_toFinset,←e.leaf.points]
  obtain ⟨moved,outer_,same⟩ := relocated (s:=cacheState) (table:=table) check rfl tree valid old vis need
  refine ⟨n,z,go,mon,check,layout_,origin,packet,slot,dead,node_,sib,ys,cm,tab,tree,same,?_⟩
  intro p hit take
  have yes (q) (hq : q∈newlyVisible z.store (z.store.erase p)) : live q=true := by
    rw [same] at hq
    obtain ⟨seen,hidden⟩ := List.mem_filter.mp hq
    have before := Finset.mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp seen))
    have no : q∉vertexFinset (a.store∪X₀.toFinset) := fun mem =>
      of_decide_eq_true hidden (mem_upperChain.mpr (mem_vertexFinset.mp mem))
    exact alive _ ((Finset.mem_union.mp before).resolve_right (fun mem => no (vis mem))) no
  apply returned (visit p hit yes take _)
  rw [outer_]
  exact no_second_rebuild old vis need canonical moved p

theorem Entry.empty (e : Entry D live send mem a [] parent node owner pivot ps) (cacheState : Cache) (table : LocatorTable)
    (source : mem.reg 12=.ptr parent) (counts : Counts mem.heap parent node owner a.store ([] : List Point).toFinset)
    (nonempty : a.store.Nonempty) (absent : pivot.point∉a.store) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf ([] : List Point)) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation (program.bank 6)).Runs mem n (ForkPath.clock z-ForkPath.clock u) (mem.size + 9*(vertexFinset a.store ∩ vertexFinset (a.store∪([] : List Point).toFinset)).card + 3) ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true .leaf .leaf) step_ u z ∧ Rebuilt (Placed D e.outer owner) publicOps D e.site.rep a ([] : List Point) parent owner e.outer n.heap z ∧
      Origin D parent owner e.outer e.site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent ∧
      ∃sib ys cm tab,z.tree=.fork sib (.leaf ys) cm tab ∧
      z.store=a.store∪([] : List Point).toFinset ∧
      ∀p∈UpperChain z.store,∀take,Returned D live parent node owner e.outer
        (n.put 0 (.ptr (D.base p))) z sib ys cm tab p take := by
  have canonical : vertexFinset a.store=a.store := by
    rw [TraversalState.store,e.tree,Node.store,←upperChain_toFinset,←e.leaf.points]
  apply e.checked cacheState table source counts (by simp) (by simp)
  · have pos := Finset.card_pos.mpr nonempty
    simp only [needsExtraction,List.toFinset_nil,Finset.union_empty,canonical,Finset.card_empty]
    omega
  · intro q hq no
    simp [canonical,hq] at no
  · simpa using absent

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
