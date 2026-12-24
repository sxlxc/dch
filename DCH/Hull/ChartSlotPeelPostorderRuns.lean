module

public import DCH.Hull.ChartSlotPeelPostorderDone
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A single postfix stream on six-word rows builds arbitrarily deep primary trees.
Each entry uses its last three words for the result pointer, the stack link and the base handle. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve : ℕ}

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}

namespace Postorder
open Descent (Fragment Program)
open Cleanup (frame_read)
variable {p q : Point} {ps qs : List Point} {fr : Rows 6}
  {row : Slot.Row} {tail prev : Word} {peak cost len level : ℕ}
variable {idx lhs rhs : ℕ} {cells used : Finset ℕ} {addr : Point → ℕ}
    {e_ : JoinDelete.Physical.Directory}
set_option maxHeartbeats 600000 in
theorem run (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (control : Control src (.ptr i) prev)
    (tape : Tape frame addr n ps i tail j cells) (nd : ps.Nodup) :
    Completed hs ranks d H m mate frame addr src n ps prev tail j cells := by
  induction n generalizing src H d m mate frame ps i tail j cells prev with
  | zero =>
    cases tape with
    | tip cmd => exact complete_tip hs d ok closed old control cmd
  | succ n ih =>
    cases tape with
    | @fork _ ps qs _ mid lhs rhs _ _ U V one two apart fresh cmd =>
      obtain ⟨un,uq,sep⟩ := List.nodup_append.mp nd
      obtain ⟨u₁,k₁,H₁,m₁,f₁,d₁,l,n₁,Y₁,a₁,b₁,c₁,p₁,run₁,entry₁,end₁,ok₁,
        keep₁,alive₁,more₁,preserved₁,first,ctrl₁,_,tree₁,active₁,lines₁,w₁,other₁,base₁,pay₁⟩ :=
        ih d ok closed old control one un
      obtain ⟨u₂,k₂,H₂,m₂,f₂,d₂,r,n₂,Y₂,a₂,b₂,c₂,p₂,run₂,entry₂,end₂,ok₂,
        keep₂,alive₂,more₂,preserved₂,second,ctrl₂,_,tree₂,active₂,lines₂,w₂,other₂,base₂,pay₂⟩ :=
        ih d₁ ok₁ alive₁ tree₁.family.controller ctrl₁ (two.keep preserved₁ apart.symm) uq
      have dis : Disjoint l.lines r.lines := by
        rw [lines₁,lines₂]
        exact Finset.disjoint_left.mpr fun x hx hy =>
          sep _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy) rfl
      have outside : ∀p∈ps,d₂.base p=d₁.base p :=
        fun _ hx => other₂ _ (fun hy => sep _ hx _ hy rfl)
      have fixed := (tree₁.extend more₂).change (e:=d₂) (by
        intro x hx
        exact outside _ (List.mem_toFinset.mp (lines₁ ▸ hx)))
      have left_ := first.keep preserved₂ (Finset.disjoint_left.mp apart one.last)
      have prior_ := preserved₁.chain preserved₂
      obtain ⟨u,k,J,next,f,node,Y,fuel,go,issued,kept,alive,more,preserved,pushed,ctrl,root,
          tree,present,due⟩ :=
        run_fork fixed tree₂ active₁ active₂ dis (w₁.trans w₂.symm) ok₂ alive₂ ctrl₂
          (cmd.keep prior_ fresh) left_ second
      have last_ := Partial.of_step ctrl₂.command ctrl₂.zero go
      have seq := (run₁.then run₂).then last_
      have held := prior_.chain preserved
      rw [Finset.union_singleton] at held
      refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,seq,le_max_of_le_left (le_max_of_le_left entry₁),
        le_max_of_le_right go.output_size,issued,(keep₁.trans keep₂).trans kept,alive,
        (more₁.trans more₂).trans more,held,pushed,ctrl,root,tree,present,?_,?_,?_,?_,?_⟩
      · rw [List.toFinset_append,←lines₁,←lines₂]
        exact (BlockState.primary hs).join_set _ _ dis
      · have sum : ((BlockState.primary hs).join l r).ret.weight=l.weight+r.weight :=
          (BlockState.primary hs).join_weight l r
        rw [sum,w₁,w₂,pow_succ,Nat.mul_two]
      · intro x hx
        simp only [List.mem_append,not_or] at hx
        exact (other₂ x hx.2).trans (other₁ x hx.1)
      · have was := base₁.keep preserved₂
          (fun _ hx => Finset.disjoint_left.mp apart (one.leaves hx)) outside
        have all : Returned f₂ addr d₂ (ps++qs) := by
          intro x hx
          exact (List.mem_append.mp hx).elim (was _) (base₂ _)
        apply all.keep preserved _ (fun _ _ => rfl)
        intro x hx equal
        apply fresh
        rw [←Finset.mem_singleton.mp equal]
        exact Finset.mem_union.mpr ((List.mem_append.mp hx).imp one.leaves two.leaves)
      exact Paid.combine pay₁ pay₂ ⟨entry₁,end₁,entry₂,end₂⟩ w₁ w₂ due


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
