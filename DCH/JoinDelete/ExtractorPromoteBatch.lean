module

public import DCH.JoinDelete.ExtractorPromoteChild
import Mathlib.Tactic

/-! Cost and space of moving an entire ordered set of points from a lower leaf. No child execution is supplied. -/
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

theorem move_stats (hist : MoveRun (CheckedRun.atForm publicOps live .leaf) a L b)
    (valid : a.tree.Valid layout) :
    b.mergerTime=a.mergerTime ∧ b.mergerUnits=a.mergerUnits+L.length ∧
    b.store.card+L.length=a.store.card ∧ b.store=a.store \ L.toFinset := by
  induction hist with
  | nil => simp
  | @cons a p t packet ps b step tail ih =>
    obtain ⟨eq,time,units,_⟩ := leaf_trace step valid
    have ok : p∈a.store ∧ t.tree.Valid layout := by
      cases step with
      | finish path flush check =>
        cases path with
        | leaf A B p time units =>
          generalize packet.reverse=out at flush
          cases flush
          cases check with
          | keep =>
            exact ⟨by simp [TraversalState.store,Node.store],(LeafRemove.erase_geometry A B p live valid).2⟩
        | @up side _ _ _ _ _ _ _ _ _ child _ _ _ _ _ => cases side <;> contradiction
    obtain ⟨clock,moves,size,rest⟩ := ih ok.2
    rw [eq,Finset.card_erase_of_mem ok.1] at size
    have : 0<a.store.card := Finset.card_pos.mpr ⟨p,ok.1⟩
    refine ⟨clock.trans time,?_,?_,?_⟩
    · simp only [List.length_cons];omega
    · simp only [List.length_cons];omega
    · ext q
      simp [rest,eq,not_or];tauto

theorem batch (live : Point → Bool) (s : Mem)
    (leaf : Leaf D s.heap node xs) (tree : a.tree=.leaf (xs.map Cell.point))
    (bases : ∀c∈outer,c.base=D.base c.point)
    (apart : (outer.map Cell.addr).Disjoint (node::xs.map Cell.addr))
    (view : View s.heap outer X owner) (points : outer.map Cell.point=UpperChain (a.store∪X))
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : s.reg 10=head outer) (own : s.reg 11=.ptr owner) (atNode : s.reg 12=.ptr node) :
    let P := vertexFinset a.store ∩ vertexFinset (a.store∪X)
    ∃ (n : Mem) (b : TraversalState Cache),
      (ExtractorMove.program program).Runs s n (79*P.card+9) s.size ∧
      n.size+P.card=s.size ∧ b.store=a.store \ P ∧
      Rep D s.heap node xs n.heap b ∧ View n.heap outer X owner ∧
      n.reg 11=.ptr owner ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil ∧ n.reg 15=head outer ∧
      MoveRun (CheckedRun.atForm publicOps live .leaf) a (extractList a.store X) b := by
  let spent (a : TraversalState Cache) := 39*a.mergerUnits
  have tick (a b : TraversalState Cache) (_ : b.mergerTime=a.mergerTime)
      (eq : b.mergerUnits=a.mergerUnits+1) : spent a+39≤spent b := by simp [spent,eq,Nat.mul_add]
  have state : Rep D s.heap node xs s.heap a :=
    ⟨⟨xs,tree,leaf,List.Subset.refl _,rfl,fun _ _ _ _ _ _ => rfl⟩,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨n,b,go,_,_,final,view',r11,r12,r13,r15,hist,_⟩ :=
    ExtractorMove.program_runs (metered spent tick live s.size bases apart)
      s a state view le_rfl points old visible need cur own atNode
  obtain ⟨_,units,size,after⟩ := move_stats hist (by rw [tree];exact leaf.points)
  have unique : (extractList a.store X).Nodup :=
    ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  have len := List.toFinset_card_of_nodup unique
  rw [extractList_set old visible] at len after
  obtain ⟨ys,fin,remain,_,card,_⟩ := final.contents
  have counted (zs : List Cell) (ok : zs.map Cell.point=UpperChain (zs.map Cell.point).toFinset) :
      (zs.map Cell.point).toFinset.card=zs.length := by
    have uniq : (zs.map Cell.point).Nodup := by
      rw [ok]
      exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
    rw [List.toFinset_card_of_nodup uniq,List.length_map]
  have oldCard : a.store.card=xs.length := by rw [TraversalState.store,tree];exact counted _ leaf.points
  have newCard : b.store.card=ys.length := by rw [TraversalState.store,fin];exact counted _ remain.points
  rw [newCard,oldCard] at size
  refine ⟨n,b,go.mono ?_ le_rfl,?_,after,final,view',r11,r12,r13,r15,hist⟩
  · unfold spent;omega
  · unfold Store.size;omega

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
