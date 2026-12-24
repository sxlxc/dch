module

public import DCH.JoinDelete.ExtractorRouteStart
import Mathlib.Tactic

/-! Project all public calls to the same finite manager and sum the actual clocks in their replies. -/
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

open Merger.Physical.PaperReplace.Direct
open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))
variable {last : Port.Store} {book' : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}
  {c : Specialized.Setting}

/-- The public trace follows one finite manager throughout, even when
calls alternate between input sides. Adjacent calls share the concrete
manager, both books, the native session, and the public cache. -/
inductive Series (c : Specialized.Setting) (D : Physical.Directory) (h : Storage)
    (dir l r : ℕ) :
    History.State → Port.Image c → Cache → List Request →
    History.State → Port.Image c → Cache → List (CallResult Cache) → ℕ → ℕ → Prop
  | nil {s : History.State} {store : Port.Store} {loc : LocatorTable}
      (a : c∈store.paper.base.support) (good : Ready D h dir l r s store loc)
      (phi : Port.phi (Port.image store c a)=credit (cache s store loc)) :
      Series c D h dir l r s (Port.image store c a) (cache s store loc) []
        s (Port.image store c a) (cache s store loc) [] 0
        (s.heap.keys.card+3*Books.ops.space store.paper)
  | cons {s w z : History.State} {b : Port.Store} {book : LocatorTable}
      {e : Request} {es : List Request} {u t : Local} {i time high : ℕ}
      {a : CallResult ResidentState} {fields : Port.Table a.state}
      {ans : CallResult Cache} {rest : List (CallResult Cache)}
      {last : Cache} {q : Port.Image c}
      (f : c∈b.paper.base.support) (g : c∈a.state.base.support)
      (call : Returned D h dir l r s b book e a fields w u t i ans)
      (trace : Port.Concrete D h dir l r s (Port.image b c f) book.locate e w
        (Port.image ⟨a.state,fields⟩ c g) (successorBook s b book e a).locate
        u t i ans.time (Port.peak u b e.packet.length a))
      (tail : Series c D h dir l r w (Port.image ⟨a.state,fields⟩ c g) ans.state es
        z q last rest time high) :
      Series c D h dir l r s (Port.image b c f) (cache s b book) (e::es)
        z q last (ans::rest) (ans.time+time) (max (Port.peak u b e.packet.length a) high)

theorem linked
    (run : Port.Executes D h dir l r w b book jobs z last book' calls time high) :
    ∀ᶠ c in arena_,∃(x : c∈b.paper.base.support) (y : c∈last.paper.base.support) (replies : List (CallResult Cache)),
      Port.phi (Port.image b c x)=Books.potential b.paper ∧
      Port.phi (Port.image last c y)=Books.potential last.paper ∧
      Series c D h dir l r w (Port.image b c x) (cache w b book) jobs
        z (Port.image last c y) (cache z last book') replies time high := by
  induction run with
  | @nil s b book valid prior =>
    filter_upwards [Port.credits b] with c val
    obtain ⟨x,eq⟩ := val
    exact ⟨x,x,[],eq,eq,.nil x ⟨valid,prior⟩ eq⟩
  | @cons s w z e es u t i time high b last book next a fields calls head _ ih =>
    filter_upwards [Port.credits b,ih] with c val tail
    obtain ⟨f,hf⟩ := val
    obtain ⟨g,k,rest,hg,hk,walk⟩ := tail
    refine ⟨f,k,reply s w b book e a::rest,hf,hk,.cons f g (result head) (head.concrete f g hf hg) ?_⟩
    rw [state_eq head]
    exact walk

theorem Series.account {x y : Port.Image c} {s v : Cache} {replies : List (CallResult Cache)}
    (run : Series c D h dir l r w x s jobs z y v replies time high) :
    (replies.map CallResult.time).sum=time ∧ replies.length=jobs.length := by
  induction run with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ ih => simp [ih.1,ih.2]

def reportSize (replies : List (CallResult Cache)) :=
  (replies.map fun ans => ans.output.length).sum

theorem Series.size {x y : Port.Image c} {s v : Cache} {replies : List (CallResult Cache)}
    (run : Series c D h dir l r w x s jobs z y v replies time high) :
    units w.input jobs=jobs.length+RimDelete.packetSize jobs+reportSize replies := by
  induction run with
  | nil => rfl
  | cons _ _ call _ _ ih =>
    rw [call.executed.update] at ih
    simp only [units,Request.units,RimDelete.packetSize,reportSize,List.map_cons,List.sum_cons,
      List.length_cons,call.ordered,List.length_map] at *
    omega

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
