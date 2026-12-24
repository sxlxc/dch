module

public import DCH.JoinDelete.ExtractorRouteFirst
public import DCH.JoinDelete.JoinStacks
import Mathlib.Tactic

/-! The two attachment passes can share old occurrence stacks. Coordinates identify the stacks that the lower pass leaves alone. -/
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

open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

/-- Ghost description of the stacks after a single attachment. -/
def added (slots : Point → List ℕ) (xs : List Cell) (p : Point) :=
  if h : ∃c∈xs,c.point=p then (Classical.choose h).addr::slots p else slots p

theorem added_at (hull : JoinVisibility.HullList D h S xs) (hc : c∈xs) :
    added slots xs c.point=c.addr::slots c.point := by
  unfold added
  split
  · rename_i found
    obtain ⟨mem,eq⟩ := Classical.choose_spec found
    rw [(List.inj_on_of_nodup_map (JoinFork.points_nodup hull)) mem hc eq]
  · exact False.elim (by rename_i no;exact no ⟨c,hc,rfl⟩)

theorem tagged (a : Stack h c.base (slots c.point)) (base : Base h c)
    (mem : i∈c.base::slots c.point) : PointsAt h i c.point := by
  rcases List.mem_cons.mp mem with rfl|hit
  · exact .inr ⟨c,rfl,rfl,base⟩
  · exact .inl ⟨⟨i,c.base,c.point⟩,rfl,rfl,a.bases _ hit,base⟩

theorem preserve_stack (fr : BatchFrame h k slots xs) (hull : JoinVisibility.HullList D h S xs)
    (ready : ∀x∈xs,Stack h x.base (slots x.point))
    (old : Stack h c.base (slots c.point)) (base : Base h c)
    (absent : ¬∃x∈xs,x.point=c.point) : Stack k c.base (slots c.point) := by
  refine old.transport ?_
  intro j hit field
  apply fr.outside
  intro q hq collision
  have payload := Chain.hasPayload hull.chain hq
  have second : PointsAt h j q.point := by
    rcases List.mem_cons.mp collision with rfl|mem
    · exact .inl ⟨q,rfl,rfl,payload⟩
    · exact tagged (ready _ hq) payload.2 mem
  exact absent ⟨q,hq,second.unique (tagged old base hit)⟩

theorem updated_stack (fr : BatchFrame h k slots xs) (hull : JoinVisibility.HullList D h S xs)
    (ready : ∀x∈xs,Stack h x.base (slots x.point))
    (post : ∀x∈xs,After k slots node x)
    (old : Stack h c.base (slots c.point)) (base : Base h c)
    (ref : c.base=D.base c.point) : Stack k c.base (added slots xs c.point) := by
  by_cases seen : ∃x∈xs,x.point=c.point
  · obtain ⟨q,hq,same⟩ := seen
    rw [ref,←same,←hull.handles _ hq,added_at hull hq]
    exact (post q hq).stack
  · have unchanged : added slots xs c.point=slots c.point := by
      unfold added;split
      · contradiction
      · rfl
    rw [unchanged]
    exact preserve_stack fr hull ready old base seen

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
