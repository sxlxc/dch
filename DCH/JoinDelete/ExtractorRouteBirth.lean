module

public import DCH.JoinDelete.ExtractorRouteAscend
import Mathlib.Tactic

/-! Retain the header returned by creation and expose the initial frame, bases and new publication slots needed by a physical parent. -/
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

variable {S R U : Finset Point} {m n : Mem} {node N : ℕ} {cells : List Cell}
  {ans : CallResult Cache}
open Merger.Physical.BridgeCode (exclusive)

/-- Creation retains the input heap and returns the parent header in
register thirteen. The external slot of every visible point is fresh. -/
structure Born (D : Physical.Directory) (m n : Mem) (node l r : ℕ)
    (S R : Finset Point) (N : ℕ) (cells : List Cell) (x : Site)
    (ans : CallResult Cache) : Prop where
  actual : ∃dir start a fields,
    Created D m n node dir l r S R N cells start a fields ans ∧
    x=⟨dir,start.l,start.r,initial start,⟨a.state,fields⟩,firstBook (inputsAt false S R) a⟩
  top : n.reg 13=.ptr node
  heap : x.heap=n.heap
  input : x.input=inputsAt false S R
  shared : Ready D m.heap x.dir x.l x.r x.current x.manager x.slots
  state : ans.state=x.data
  bases : ∀p∈x.input.points,D.base p∈m.heap.keys
  fresh : ∀q∈x.input.visible,∃i,x.Slot q i ∧ i∉m.heap.keys
  root : JoinLevel.Root n.heap node x.dir l r cells
  hull : JoinVisibility.HullList D n.heap (S∪R) cells
  work : ans.time+credit x.data≤Port.totalRate Books.rate*(1+N)
  peak : ans.peak≤Port.enlarge Books.rate*(1+N)
  live : ops.space x.data≤cap_*(1+N)
  size : n.size≤m.size+3*N+4

theorem input_base (hull : JoinVisibility.HullList D h S xs)
    (hit : p∈UpperChain S) : D.base p∈h.keys := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (hull.points ▸ hit)
  rw [←hull.handles _ hc]
  exact Finmap.mem_of_lookup_eq_some (Chain.hasPayload hull.chain hc).2.choose_spec.1

theorem Born.before (born : Born D m n node l r S R N cells x ans) :
    Extends m.heap n.heap := by rw [←born.heap];exact born.shared.physical.ext

theorem Born.owned (born : Born D m n node l r S R N cells x ans) :
    Bases D x x.dir := by
  intro p hp eq
  exact (born.shared.physical.private_ _ (born.bases p hp)).header (List.mem_cons.mpr (.inl eq))

theorem birth (m : Mem) (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (left : JoinVisibility.HullList D m.heap S A) (right : JoinVisibility.HullList D m.heap R B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (dis : Disjoint S R) :
    ∃n node cells x ans,Born D m n node l r S R (A.length+B.length) cells x ans := by
  let I := inputsAt false S R
  obtain ⟨a,manager⟩ := Books.create_total (I:=I) (by simp [I,inputsAt,Inputs.Legal])
  obtain ⟨n,node,dir,out,act,root,hull,⟨c⟩,_,_,top,_,home,_⟩ :=
    Init.fork_runs m lhs rhs left right leftReg rightReg
  have list_ : out.map Cell.point=I.visible := hull.points.trans (inputsAt_visible _ _ _).symm
  have session := start_session c list_
  obtain ⟨reg,v⟩ := session.resident.1.index
  have st : TwoSource.Staged (Port.state n) I dir c.l c.r c.a c.b (locate c.entries) I.visible :=
    ⟨v.legal,⟨home,v.roots.leftHeader,v.roots.rightHeader,v.roots.leftSource,v.roots.rightSource⟩,
      v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,v.privateHeaders,
      v.refs,fun _ _ => id⟩
  obtain ⟨links,channel,current⟩ := Port.start_good st (Port.disjoint dis) manager
  have amount : RimDelete.count I=A.length+B.length := by
    simp [I,RimDelete.count,inputsAt,←left.points,←right.points]
  have c₀ : Port.Built D m n node dir l r S R (A.length+B.length) out c a links :=
    ⟨amount,act,root,hull,home,Port.input_chain lhs leftReg left.points left.handles,
      Port.input_chain rhs rightReg right.points right.handles,manager,channel,session,current⟩
  have created := built c₀
  let x : Site := ⟨dir,c.l,c.r,initial c,⟨a.state,links⟩,firstBook I a⟩
  refine ⟨n,node,out,x,_,⟨dir,c,a,links,created,rfl⟩,top,rfl,rfl,created.fresh,rfl,?_,?_,
    root,hull,created.work,created.space,created.live,act.output_size⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (fun hit => input_base left (List.mem_toFinset.mp hit))
      (fun hit => input_base right (List.mem_toFinset.mp hit))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (list_ ▸ hp)
    have fresh := c.output q.addr (List.mem_map_of_mem hq)
    refine ⟨q.addr,⟨external_of_transfer c.stored fresh,c.locators q hq⟩,?_⟩
    intro mem
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    exact fresh (Finmap.mem_of_lookup_eq_some (c.before _ _ lk))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
